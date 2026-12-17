import ExactCVP.ReleaseSVPBoostPhysical

/-!
# Saving and restoring the input pointer

The tag gate uses register 228 as a counter. Two straight-line instructions
save its incoming value in 14 and initialize 15 to zero. Both survive the
entire returning call. One addition restores 228 before reuse. The two
fixed texts require no initial contents at 14, 15, or the destination.
-/

namespace CVPRelease.SVPBoost

open Guest CVPRelease.Flow Simulation
open LinftySVP.Algorithm (Program State Memory bits run)
open LinftySVP.Algorithm.Structured (At fragment SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib.Compose

def saveOps : Ops :=
  [.const ⟨15, by decide⟩ 0, .add ⟨14, by decide⟩ ⟨228, by decide⟩ ⟨15, by decide⟩]

def reloadOps : Ops := [.add ⟨228, by decide⟩ ⟨14, by decide⟩ ⟨15, by decide⟩]

def saveText : Text := block saveOps

def reloadText : Text := block reloadOps

def saveCode (pc : ℕ) : Program := fragment ctl (lowered saveText) pc

def reloadCode (pc : ℕ) : Program := fragment ctl (lowered reloadText) pc

theorem save_code (pc : ℕ) : saveCode pc = [.const 15 0, .add 14 228 15] := rfl
theorem reload_code (pc : ℕ) : reloadCode pc = [.add 228 14 15] := rfl

theorem clean_text : RSA.Machine.Primitives.coinFree (lowered saveText) = true ∧
    RSA.Machine.Primitives.coinFree (lowered reloadText) = true := ⟨rfl, rfl⟩

variable {H S : Program} {F p out d n T : ℕ} {s t : State} {v : Memory}
  {ν : PMF (Exit Mark)} {x : List Bool}

theorem save_block (hi : 257 ≤ F) (fit : p ≤ F) (ptr : v 228 = ↑p) :
    Parse.Block (Parse.window F 0) saveOps v {14, 15} := by
  let w := Parse.window F 0
  have room : 257 ≤ w.hi := hi
  have wp := address_word (w := w) fit
  have z : bits 0 = 0 := rfl
  apply Parse.block_proof
  · change safeBlock w saveOps v
    simp [saveOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, ptr]
    (repeat' apply And.intro) <;> first | assumption | omega
  · simp [saveOps, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.writeAddress]

theorem reload_block (hi : 257 ≤ F) (fit : p ≤ F) (ptr : v 14 = ↑p) (zero : v 15 = 0) :
    Parse.Block (Parse.window F 0) reloadOps v {228} := by
  let w := Parse.window F 0
  have room : 257 ≤ w.hi := hi
  have wp := address_word (w := w) fit
  have z : bits 0 = 0 := rfl
  apply Parse.block_proof
  · change safeBlock w reloadOps v
    simp [reloadOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.instruction, memoryAddresses, operands, ptr, zero]
    (repeat' apply And.intro) <;> first | assumption | omega
  · simp [reloadOps, writesIn, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.writeAddress]

/-- The structured small-step guarantees hold for arbitrary placement. -/
theorem save_runs (hi : 257 ≤ F) (fit : p ≤ F) (ptr : v 228 = ↑p) :
    Runs (Parse.window F 0) saveText v 2 {14, 15}
      (fun u => u 14 = ↑p ∧ u 15 = 0) := by
  apply (save_block hi fit ptr).runs.result
  rintro _ _ rfl
  simp [evalBlock, saveOps, LinftySVP.Algorithm.Structured.Named.Op.lower,
    LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, ptr]

theorem reload_runs (hi : 257 ≤ F) (fit : p ≤ F) (ptr : v 14 = ↑p) (zero : v 15 = 0) :
    Runs (Parse.window F 0) reloadText v 1 {228} (fun u => u 228 = ↑p) := by
  apply (reload_block hi fit ptr zero).runs.result
  rintro _ _ rfl
  simp [evalBlock, reloadOps, LinftySVP.Algorithm.Structured.Named.Op.lower,
    LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, ptr, zero]

/-- The private saved pair is established by the prologue. -/
structure Ready (F p out d n : ℕ) (s : State) (x : List Bool) : Prop
    extends start : Decode.Start F p out d n s x where
  saved : s.mem 14 = ↑p
  zero : s.mem 15 = 0

theorem save_visit (st : Decode.Start F p out d n s x) (pl : Placed H s.pc (saveCode s.pc)) :
    ∃ t, Parse.Visit (Parse.window F 0) saveOps {14, 15} H s t ∧ Ready F p out d n t x := by
  have hi := st.high
  have lo := st.low
  have fit := st.fits
  obtain ⟨t, a⟩ := (save_block hi (by omega) st.ptr).visit st.live (P := H) pl
  have path : t ∈ (run H 2 s).support := by
    rw [show run H 2 s = PMF.pure t from a.span.run]; simp
  have keep (i : ℕ) (h : 15 < i) : t.mem i = s.mem i := a.frame i (by simp; omega)
  have saved : t.mem 14 = (p : ℤ) ∧ t.mem 15 = 0 := by
    rw [a.mem]
    simp [evalBlock, saveOps, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, st.ptr]
  refine ⟨t, a, ⟨⟨⟨a.live, Input.run_wellFormed st.well path,
    (keep _ (by decide)).trans st.bank, (keep _ (by decide)).trans st.ptr, hi, lo, fit,
    (keep _ (by omega)).trans st.header, fun i => (keep _ (by omega)).trans (st.tags i),
    fun i h => (keep _ (by omega)).trans (st.clean i h)⟩,
    (keep _ (by decide)).trans st.dest, st.above, st.room⟩, st.aboveControl, st.pos, st.rank,
    (a.frame _ (by simp)).trans st.expected, (a.frame _ (by simp)).trans st.dst,
    st.sep, st.array⟩, saved.1, saved.2⟩

/-- Re-establish the full calling convention after every decoded outcome,
including gate rejection, partial parsing, a wrong rank and zero. -/
theorem reload_visit (st : Ready F p out d n s x) (r : Decode.Run H S F p out d n s x T ν)
    {e : Exit (Reply n)} (he : e ∈ (ν.map (Decode.readExit n d)).support)
    (pl : Placed H e.state.pc (reloadCode e.state.pc)) :
    ∃ t, Parse.Visit (Parse.window F 0) reloadOps {228} H e.state t ∧ Ready F p out d n t x := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp he
  have a := r.valid y hy
  have hi := st.high
  have lo := st.low
  have fit := st.fits
  have above := st.above
  have sep := st.sep
  have keeps (i : ℕ) (il : 12 ≤ i) (iu : i ≤ 216) : y.state.mem i = s.mem i :=
    a.frame i (by omega) il (by omega) (by omega) (by omega) (by omega) (by omega)
  have ptr := (keeps 14 (by decide) (by decide)).trans st.saved
  have zero := (keeps 15 (by decide) (by decide)).trans st.zero
  obtain ⟨t, b⟩ := (reload_block hi (by omega) ptr zero).visit a.live (P := H) pl
  have path : t ∈ (run H 1 y.state).support := by
    rw [show run H 1 y.state = PMF.pure t from b.span.run]; simp
  have restored : t.mem 228 = (p : ℤ) := by
    rw [b.mem]
    simp [evalBlock, reloadOps, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, ptr, zero]
  have source (i : ℕ) (h : i ≤ x.length) : t.mem (p+i) = s.mem (p+i) :=
    (b.frame _ (by simp; omega)).trans (a.input i h)
  have tags : Pilot.B.Tagged t.mem (p+1) x := by
    intro i
    rw [Nat.add_assoc, source _ (by omega), ← Nat.add_assoc]
    exact st.tags i
  refine ⟨t, b, ⟨⟨⟨b.live, Input.run_wellFormed a.well path,
    (b.frame _ (by simp)).trans a.regs.1, restored, hi, lo, fit,
    (source 0 (Nat.zero_le _)).trans st.header, tags,
    fun i h => (b.frame _ (by simp; omega)).trans (a.clean i h)⟩,
    (b.frame _ (by simp)).trans ((keeps _ (by decide) le_rfl).trans st.dest),
    above, st.room⟩, st.aboveControl, st.pos, st.rank,
    (b.frame _ (by simp)).trans (r.saved hy).1, (b.frame _ (by simp)).trans (r.saved hy).2.1,
    sep, st.array⟩, (b.frame _ (by simp)).trans ptr, (b.frame _ (by simp)).trans zero⟩

#print axioms saveOps
#print axioms reloadOps
#print axioms saveText
#print axioms reloadText
#print axioms saveCode
#print axioms reloadCode
#print axioms save_code
#print axioms reload_code
#print axioms clean_text
#print axioms save_block
#print axioms reload_block
#print axioms save_runs
#print axioms reload_runs
#print axioms save_visit
#print axioms reload_visit

end CVPRelease.SVPBoost
