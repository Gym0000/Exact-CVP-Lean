import ExactCVP.ReleaseAddressPrepare

/-!
# Handoff to library text

The raw macros pay their exact charge before any library continuation.
The library window, step limit and write set concern only the continuation.
In particular they impose no word bound on the incoming relocation state.
-/

namespace CVPRelease.Address

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVPRelease.Guest

variable {P : Program} {pc stop k c ticks : ℕ} {m u : Memory} {E D : Finset ℕ}
  {w : Window} {body : Text} {post : Memory → Prop}

/-- A raw interval followed by an arbitrary certified library fragment.
The prefix guarantee includes every actual instruction of both pieces. -/
theorem Returns.thenRuns (h : Returns P pc m stop u k c E)
    (cont : Runs w body u ticks D post)
    (placed : Placed P stop (fragment ctl (lowered body) stop))
    (s : State) (hp : s.pc = pc) (hm : s.mem = m) (live : s.halted = false) :
    ∃ j ≤ ticks, ∃ z : State, run P (k + j) s = PMF.pure z ∧
      z.pc = stop + (lowered body).size ∧ z.halted = false ∧ post z.mem ∧
      z.time ≤ s.time + c + w.unit (stop + (lowered body).size) * j ∧
      WritePrefix P s (k + j) (E ∪ D) ∧ SameOutside (E ∪ D) m z.mem := by
  obtain ⟨t, path, pt, lt, mt, ct, wt⟩ := h.exec s hp hm live
  obtain ⟨v, j, steps, hj, hv, outside, pre⟩ := cont
  obtain ⟨z, mz, pz, lz, span⟩ := steps t mt
  have atPC : At P t.pc (fragment ctl (lowered body) t.pc) := by rw [pt]; exact placed
  have tail := span P lt atPC (stop + (lowered body).size) (by rw [pt])
  refine ⟨j, hj, z, ?_, by rw [pz, pt], lz lt, mz.symm ▸ hv, ?_, ?_, ?_⟩
  · rw [run_add, path, PMF.pure_bind, tail.run]
  · rw [← ct]
    exact tail.time
  · exact writePrefix_append path (writePrefix_mono wt Finset.subset_union_left)
      (writePrefix_mono (pre P t mt lt atPC) Finset.subset_union_right)
  · rw [mz]
    exact h.outside.union_trans outside

/-- A finite deterministic block always has a window for the addresses
and values it actually reads. The chosen window allocates no memory. -/
theorem block_window (ops : Ops) (m : Memory)
    (det : ∀ op ∈ ops, ∀ r, op.lower bank 0 ≠ .fairBit r) :
    ∃ w : Window, safeBlock w ops m := by
  suffices ∃ hi width : ℕ, ∀ w : Window, hi ≤ w.hi → width ≤ w.width → safeBlock w ops m by
    obtain ⟨hi, width, h⟩ := this
    exact ⟨⟨258, hi, width, by decide⟩, h _ le_rfl le_rfl⟩
  induction ops generalizing m with
  | nil => exact ⟨0, 0, fun _ _ _ => trivial⟩
  | cons op ops ih =>
    let i := (op.lower bank 0).instruction
    let addrs := (memoryAddresses m i).toFinset
    let words := (operands m i).toFinset
    obtain ⟨hi, width, rest⟩ := ih ((op.lower bank 0).eval m false)
      (fun j hj => det j (List.mem_cons_of_mem _ hj))
    refine ⟨max hi (addrs.sup Nat.succ), max width (words.sup bits), fun w hhi hw =>
      ⟨det op (by simp), ⟨?_, ?_⟩, rest w (le_of_max_le_left hhi) (le_of_max_le_left hw)⟩⟩
    · intro a ha
      have mem : a ∈ addrs := List.mem_toFinset.mpr ha
      exact Nat.lt_of_succ_le ((Finset.le_sup (f := Nat.succ) mem).trans (le_of_max_le_right hhi))
    · intro z hz
      have mem : z ∈ words := List.mem_toFinset.mpr hz
      exact data_word ((Finset.le_sup (f := bits) mem).trans (le_of_max_le_right hw))

/-- The pre-existing six instructions of Guest.logWrite, viewed in the
library solely for the continuation certificate. -/
def writerOps : Ops :=
  let base : Fin 256 := ⟨220, by decide⟩
  let count : Fin 256 := ⟨221, by decide⟩
  let one : Fin 256 := ⟨222, by decide⟩
  let dst : Fin 256 := ⟨223, by decide⟩
  let value : Fin 256 := ⟨224, by decide⟩
  let tmp : Fin 256 := ⟨225, by decide⟩
  [.store dst value, .add tmp count count, .add tmp tmp base, .add tmp tmp one,
   .store tmp dst, .add count count one]

theorem writer_fragment (pc : ℕ) :
    fragment ctl (lowered (block writerOps)) pc = logWrite := rfl

theorem writer_safe (m : Memory) : ∃ w, safeBlock w writerOps m := by
  apply block_window
  intro op hop r
  simp only [writerOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;> intro h <;> cases h

variable {F a : ℕ} {g : Memory} {xs : List ℕ} {guest : Instr} {v : ℤ}

/-- Exact memory of the supplied writer, including the two modified ABI
registers. Only the newly appended journal occurrence is changed. -/
noncomputable def writerMem (F : ℕ) (xs : List ℕ) (u : Memory) (a : ℕ) (v : ℤ) : Memory :=
  ((appendWrite F xs u a v).update 225 (slot F xs.length)).update 221 (xs.length + 1 : ℕ)

theorem writer_eval (hf : 257 ≤ F) (reg : Regs F xs.length u)
    (dst : u 223 = data F a) (val : u 224 = v) :
    writesIn {data F a, slot F xs.length, 225, 221} writerOps u ∧
      evalBlock writerOps u = writerMem F xs u a v := by
  have d0 : 220 ≠ data F a := by unfold data; omega
  have d1 : 221 ≠ data F a := by unfold data; omega
  have d2 : 222 ≠ data F a := by unfold data; omega
  have d3 : 223 ≠ data F a := by unfold data; omega
  have j1 : 221 ≠ slot F xs.length := by unfold slot; omega
  have j2 : 222 ≠ slot F xs.length := by unfold slot; omega
  have j5 : 225 ≠ slot F xs.length := by unfold slot; omega
  have addr : (xs.length : ℤ) + xs.length + F + 1 = (slot F xs.length : ℤ) := by
    unfold slot
    omega
  simp [writerOps, writesIn, evalBlock, Named.Op.lower, Op.writeAddress, Op.eval,
    Finsupp.update_apply]
  simp [dst, val, reg.1, reg.2.1, reg.2.2, d0, d1, d2, d3, addr, j1, j2,
    writerMem, appendWrite, Finsupp.update_comm _ j5]

/-- A concrete library certificate at the return PC. The window is a
witness, so neither the old destination nor the input value needs a bound. -/
theorem Ready.writer_runs (h : Ready P pc F g xs m guest a v u k c) (hf : 257 ≤ F) :
    Placed P (pc + 10) (fragment ctl (lowered (block writerOps)) (pc + 10)) ∧
    PrefixIn (block writerOps) u 6 {data F a, slot F xs.length, 225, 221} ∧
    SameOutside {data F a, slot F xs.length, 225, 221} u (writerMem F xs u a v) ∧
    ∃ w, Runs w (block writerOps) u 6 {data F a, slot F xs.length, 225, 221}
      (fun y => y = writerMem F xs u a v) := by
  obtain ⟨w, safe⟩ := writer_safe u
  obtain ⟨writes, out⟩ := writer_eval hf h.regs h.dest h.value
  refine ⟨by rw [writer_fragment]; exact h.writer, prefixIn_block writerOps safe writes,
    ?_, w, Runs.block writerOps safe writes out⟩
  rw [← out]
  exact evalBlock_frame writes

end CVPRelease.Address
