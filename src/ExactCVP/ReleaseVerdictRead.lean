import ExactCVP.ReleaseVerdictText

/-!
# Readback at an arbitrary caller placement

The exact sixteen-step certificate also gives preservation of the ABI and
the guest image at every earlier prefix. The accumulated time and peak can
be arbitrary on entry.
-/

namespace CVPRelease.Verdict

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Guest

variable {P : Program} {pc F : ℕ} {g m u : Memory} {xs : List ℕ} {s t : State}

/-- Unchanged caller data, journal, guest image and ABI registers. -/
structure Preserved (F : ℕ) (g : Memory) (xs : List ℕ) (m u : Memory) : Prop where
  same : SameOutside readWrites m u
  frame : Frame F m u
  regs : Regs F xs.length u
  image : Image F g xs u

theorem preserved (hf : 257 ≤ F) (reg : Regs F xs.length m) (im : Image F g xs m)
    (same : SameOutside readWrites m u) : Preserved F g xs m u := by
  have away (a : ℕ) (h : a < 223 ∨ 229 < a) : u a = m a := by
    apply same
    simp [readWrites]
    omega
  refine ⟨same, fun a _ ha => away a (by omega), ?_, ?_⟩
  · unfold Guest.Regs
    rw [away 220 (by decide), away 221 (by decide), away 222 (by decide)]
    exact reg
  · exact ⟨fun a => (away _ (by unfold data; omega)).trans (im.values a),
      fun j => (away _ (by unfold slot; omega)).trans (im.journal j), im.covered⟩

/-- All three words have concrete locations at the end of the readback. -/
structure ReadPost (F : ℕ) (g : Memory) (xs : List ℕ) (m u : Memory) : Prop
    extends Preserved F g xs m u where
  header : u 226 = g 0
  tag : u 227 = g 1
  answer : u 229 = word (Vote.observe g)

/-- Fixed text with a witness for its actual operands. The exact length
prefix is exposed separately since Runs allows shorter returning paths. -/
theorem readback_runs (hf : 257 ≤ F) (reg : Regs F xs.length m) (im : Image F g xs m) :
    ∃ w : Window, safeBlock w ops m ∧ PrefixIn text m 16 readWrites ∧
      Runs w text m 16 readWrites (fun u => u = evalBlock ops m ∧ ReadPost F g xs m u) ∧
      Clear.blockCharge ops m = readCost F (g 0) (g 1) := by
  obtain ⟨w, safe⟩ := read_safe m
  obtain ⟨head, tag, ans, charge⟩ := read_effect hf reg im
  have written := read_writes m
  have keep := preserved hf reg im (evalBlock_frame written)
  exact ⟨w, safe, prefixIn_block ops safe written,
    Runs.block ops safe written ⟨rfl, keep, head, tag, ans⟩, charge⟩

/-- An actual deterministic interval of the surrounding machine. -/
structure ReadRun (P : Program) (pc F : ℕ) (g : Memory) (xs : List ℕ) (s t : State) : Prop
    extends ReadPost F g xs s.mem t.mem where
  run_eq : run P 16 s = PMF.pure t
  live : t.halted = false
  next : t.pc = pc + readback.length
  memory : t.mem = evalBlock ops s.mem
  writes : WritePrefix P s 16 readWrites
  time : t.time = s.time + readCost F (g 0) (g 1)
  bound : t.time ≤ s.time + readBudget F (g 0) (g 1)

theorem run_readback (hf : 257 ≤ F) (live : s.halted = false) (start : s.pc = pc)
    (place : Placed P pc readback) (reg : Regs F xs.length s.mem) (im : Image F g xs s.mem) :
    ∃ t, ReadRun P pc F g xs s t := by
  obtain ⟨w, safe, pre, cert, charge⟩ := readback_runs hf reg im
  obtain ⟨u, _, _, _, ⟨rfl, post⟩, _, _⟩ := cert
  have atPC : At P s.pc (fragment ctl (lowered text) s.pc) := by
    rw [text_fragment, start]
    exact place
  obtain ⟨t, mem, pcOut, running, span⟩ := Steps.block ops safe s rfl
  have path := (span P live atPC _ le_rfl).run
  have clock := Clear.block_time safe live atPC path
  rw [charge] at clock
  rw [start] at pcOut
  exact ⟨t, mem.symm ▸ post, path, running live, pcOut, mem, pre P s rfl live atPC, clock,
    clock.le.trans (Nat.add_le_add_left (readCost_le ..) _)⟩

/-- Even the temporary pointer computations leave the entire image intact. -/
theorem read_prefix (hf : 257 ≤ F) (live : s.halted = false) (start : s.pc = pc)
    (place : Placed P pc readback) (reg : Regs F xs.length s.mem) (im : Image F g xs s.mem)
    {j : ℕ} (le : j ≤ 16) (ht : t ∈ (run P j s).support) :
    Preserved F g xs s.mem t.mem := by
  obtain ⟨_, h⟩ := run_readback hf live start place reg im
  exact preserved hf reg im (h.writes.frame j le t ht)

#print axioms readback_runs
#print axioms run_readback
#print axioms read_prefix

end CVPRelease.Verdict
