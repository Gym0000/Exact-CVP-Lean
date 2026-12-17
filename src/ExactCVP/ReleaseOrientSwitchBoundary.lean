import ExactCVP.ReleaseOrientSwitchTests

/-! # The least frontier, zero stride and real negative spills -/

namespace CVPRelease.OrientSwitch.Test

open LinftySVP.Algorithm (Program Memory run)
open OrientFork (Request Raw read)
open OrientFork.Test (load outside regs start)
open Spec (Coeff)

noncomputable def nullRequest : Request 0 0 :=
  ⟨⟨0,3⟩, 0, 0, fun _ => false, [0], [0], 265, 265, 265, 265, 265, 265⟩

theorem clean_loaded {m n : ℕ} (r : Request m n) : Guest.Clean 265 (load r dirty) :=
  fun i hi => (outside r dirty i (by omega)).trans (fresh i hi)

theorem zero_rank :
    let a := start (load nullRequest dirty)
    ∃ y, run (host opaqueSlot) 86 a = PMF.pure y ∧
      y.pc = 307 ∧ y.mem 215 = 1 ∧ y.mem 265 = 0 ∧ y.mem 217 = 266 ∧ y.mem 225 = 266 ∧
      Guest.Clean 266 y.mem ∧ y.mem 129 = 265 := by
  intro a
  have raw : Raw nullRequest a.mem :=
    ⟨by decide, by constructor <;> constructor <;> decide, regs ..,
      fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have tail : Guest.Clean nullRequest.stop a.mem :=
    fun i hi => clean_loaded _ i (by change 266 ≤ i at hi; omega)
  obtain ⟨_, y, _, ret, stage⟩ := sparse_call (s := a) raw (by decide) tail rfl (here opaqueSlot)
  have keys := ret.result.result.integer.scan.scores
  have key : y.mem 265 = 0 := (keys ⟨0, by decide⟩).trans (by simp [ScoreRAM.scores, ScoreRAM.score])
  have out : Output nullRequest opaqueSlot a nullRequest.choice y :=
    ((stage [] id).post _ ((PMF.mem_support_pure_iff ..).mpr rfl)).1
  have clean : Guest.Clean (y.mem 225).toNat y.mem := out.resident.endpoints.2.2.2.2.2.2
  rw [ret.result.ptrs.tail, Int.toNat_natCast] at clean
  exact ⟨y, ret.paid.span.run, ret.next, ret.result.result.integer.count, key,
    ret.result.ptrs.answer, ret.result.ptrs.tail, clean, out.raw.regs.free⟩

/-- The first list, second list and shift overlap at 265. The counts alone
exceed the quota by exactly one in both orders. -/
noncomputable def overflow : Request 0 1 :=
  ⟨⟨7,1⟩, 0, 0, fun _ => false, [0], List.replicate 512 0, 265, 265, 265, 777, 265, 265⟩

private theorem zero_at (k : ℕ) (i : Fin (List.replicate k (0 : Coeff 1)).length) (j : Fin 1) :
    (0 : ℤ) = (List.replicate k (0 : Coeff 1)).get i j := by simp

theorem over_input : Raw overflow (load overflow dirty) ∧ High overflow := by
  have zero := clean_loaded overflow
  refine ⟨⟨by decide, ?_, regs .., ?_, ?_, ?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
    by constructor <;> decide⟩
  · constructor <;> constructor <;>
      simp only [overflow, Request.u, Request.v, List.length_replicate] <;> decide
  · intro i j
    change Fin 1 at i
    fin_cases i
    fin_cases j
    exact zero 265 le_rfl
  · intro i j
    change load overflow dirty (265+i.val*1+j.val) = (List.replicate 512 (0 : Coeff 1)).get i j
    rw [zero _ (by omega)]
    exact zero_at 512 i j
  · intro j
    fin_cases j
    exact zero 265 le_rfl

/-- The changed high word is part of both input lists.
Both the old bank frame and the old universal prefix condition fail. -/
theorem placed_spill (Z : Program) (T : ℕ → ℕ) :
    let a := start (load overflow dirty)
    let P := host Spill.linked
    a.mem 139 = -123 ∧ a.mem 257 = 31 ∧ a.mem 264 = 64 ∧ a.mem 265 = 0 ∧
    ∃ z x y, Call overflow Spill.linked 0 326 (Spill.budget overflow a) Z T P a z
        (PMF.pure ⟨0, y, 79⟩) ∧
      run P 32 a = PMF.pure x ∧ x.mem 129 = -1 ∧ x.mem 265 = -1 ∧
      ¬Frame 777 a.mem x.mem ∧ run P 79 a = PMF.pure y ∧ y.pc = 326 ∧ y.halted = false ∧
      y.mem 139 = 777 ∧ y.mem 257 = -1 ∧ y.mem 264 = -1 ∧ y.mem 265 = 0 ∧
      y.mem 129 = 777 ∧ y.mem 216 = 0 ∧ y.mem 217 = 781 ∧ y.mem 225 = 782 ∧
      y.mem 781 = 0 ∧ Guest.Clean 782 y.mem ∧ Frame 777 a.mem y.mem ∧
      overflow.law Z T = PMF.pure 0 := by
  intro a P
  obtain ⟨raw, high⟩ := over_input
  have size : overflow.v = 512 := List.length_replicate
  have big : Meter.limit overflow.c 1 < overflow.u+overflow.v := by rw [size]; decide
  have large : overflow.cutoff < overflow.count := by rw [Request.count, size]; decide
  have clean : Guest.Clean overflow.F a.mem :=
    fun i hi => clean_loaded overflow i (by change 777 ≤ i at hi; omega)
  obtain ⟨z, x, y, c, bad, lost, changed, broken, path, pc, live, tmp, low, endLow, tag,
    ptr, top, row, freshEnd, fr⟩ :=
    Spill.closed (s := a) raw high clean rfl (here Spill.linked) large big Z T
  have val : y.mem 781 = 0 := by
    rw [OrientFork.read, ptr, Int.toNat_natCast] at row
    exact congrFun row 0
  have law := c.stage.law.symm
  rw [PMF.pure_map] at law
  have first : a.mem 265 = 0 := clean_loaded overflow 265 le_rfl
  have free : a.mem 129 = 777 := raw.regs.free
  have front : overflow.frontTicks+1+10 = 32 := by
    rw [Request.frontTicks, OrientTest.exactTicks, size]
    decide
  rw [front] at bad
  refine ⟨?_, ?_, ?_, first, z, x, y, c, bad, lost, changed, broken, path, pc, live, tmp, low,
    endLow, (fr.high 265 le_rfl (by decide)).trans first,
    (fr.regs 129 (by decide) (by decide)).trans free, tag, ptr, top, val, freshEnd, fr, law⟩
  all_goals simp [a, start, outside, dirty]

#print axioms clean_loaded
#print axioms zero_at
#print axioms zero_rank
#print axioms over_input
#print axioms placed_spill

end CVPRelease.OrientSwitch.Test
