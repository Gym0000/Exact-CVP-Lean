import ExactCVP.ReleaseFinishRateWitness

/-! # Boundary checks with the actual program and the quantitative estimates -/
namespace CVPRelease.FinishRate.Test

open LinftySVP.Algorithm (Program State Memory run)
open Spec (Basis Coeff)

theorem empty : cells 0 0 0 0 0 = 14 ∧ count 0 0 0 = 1 ∧
    rowWidth ([] : List (Coeff 0)) = 0 := by decide

theorem signed :
    rowWidth (![0,-8,7] :: ![-1,15,-16] :: [] : List (Coeff 3)) = 5 := by decide

theorem zero_stride (R K u : ℕ) :
    cells 0 0 R K u = K + 14 + 5*u := by
  simp only [cells,correctionCells,Nat.pow_eq,pow_zero,mul_zero,mul_one]
  omega

theorem many_calls (F : ℕ → ℕ) (h : ∀ i < 2^100, F (i+1) ≤ F i + cells 0 128 0 0 0) :
    F (2^100) ≤ F 0 + 2^100*(395+3*2^128) ∧
    (F (2^100)).size ≤ max (F 0).size 231 + 1 := by
  exact ⟨accumulate h le_rfl,accumulate_size h le_rfl⟩

/-- No roots or moves. The caller puts a nonzero word at the exact
returned frontier and arbitrary old data in all earlier scratch. -/
theorem sparse128 (pre post : Program) (old : Memory) :
    let H := pre ++ ListReturn.program pre.length ++ post
    let f := 653 + 3*2^128
    ∃ (s z : State) (k : ℕ), s.pc = pre.length ∧ s.mem f = -17 ∧
      run H k s = PMF.pure z ∧ z.pc = pre.length + 683 ∧ z.halted = false ∧
      z.mem 41 = 0 ∧ z.mem 248 = (f:ℤ) ∧ (z.mem 248).toNat.size = 130 ∧
      z.time ≤ s.time + cost (CorrSpace.dense 258 (CleanList.cap (0 : Basis 0 128) 0 0)
        0 128 0 0) (0 : Basis 0 128) 0 [] [] 0 0 (-7) 3 s.pc ∧
      ∀ i ≤ k, ∀ v ∈ (run H i s).support, v.mem f = -17 := by
  intro H f
  let A : Basis 0 128 := 0
  let c := dense 258 A 0 [] [] 0 0 0 (-7) 3 pre.length
  obtain ⟨s,z,k,pc,_,_,_,dirty,e,_⟩ := relocated (by decide : 258 ≤ 258) A 0 [] []
    0 0 0 (-7) (by decide : (0:ℤ) < 3) pre post 81 6 (old.update f (-17))
  have high : c.p.free ≤ f := by change 258 ≤ 653+3*2^128; omega
  have same : s.mem f = -17 := (dirty _ high).trans (by simp)
  have he : c.survivors.length = 0 := rfl
  have eq : c.endAt = f := by
    rw [c.end_eq,he]
    change 258 + cells 0 128 0 0 0 = 653 + 3*2^128
    decide
  have next : z.mem 248 = (f:ℤ) := e.out.next.trans (congrArg Nat.cast eq)
  have nil : c.out 0 = [] := by
    unfold Call.out
    rw [← CleanList.program_eq]
    rfl
  refine ⟨s,z,k,pc,same,e.law,e.pc.trans (by rw [pc]),e.live,?_,next,?_,?_,?_⟩
  · exact e.out.count.trans (by rw [nil]; rfl)
  · rw [next,Int.toNat_natCast]
    decide
  · rw [pc]
    exact e.elapsed
  · intro i hi v hv
    exact ((e.during i hi v hv).2.2.2.2.2 f (by unfold f; omega) (.inr eq.le)).trans same

/-- Repeated zero-column rows have nonzero independent counters. The
three moves and the two roots occupy no cells. Both roots survive and
one representative is returned. -/
theorem duplicates (pre post : Program) (old : Memory) :
    let H := pre ++ ListReturn.program pre.length ++ post
    ∃ (s z : State) (k : ℕ), s.mem 125 = 3 ∧ s.mem 128 = 2 ∧ s.mem 129 = 258 ∧
      run H k s = PMF.pure z ∧ z.pc = pre.length+683 ∧ z.mem 41 = 1 ∧
      TrimRAM.readRows 0 z.mem = [0] ∧ z.mem 248 = 285 := by
  intro H
  let A : Basis 0 0 := 0
  let us : List (Coeff 0) := [0,0,0]
  let raw : List (Coeff 0) := [0,0]
  let c := dense 258 A 0 us raw 0 0 0 0 1 pre.length
  obtain ⟨s,z,k,pc,_,_,h,_,e,_⟩ := relocated (by decide : 258 ≤ 258) A 0 us raw
    0 0 0 0 (by decide : (0:ℤ) < 1) pre post 0 0 old
  have one : c.out 0 = [0] := by
    have mg : CleanSetup.margin c.desc = 0 := by
      change (0 : ℤ) / ((1:ℤ) : ℚ) = 0
      norm_num
    unfold Call.out
    rw [mg, ← CleanList.program_eq]
    change CleanList.program (0 : Basis 0 0) 0 0 0 0 0 [0,0,0] [0,0] = [0]
    obtain ⟨x,eq⟩ := List.length_eq_one_iff.mp
      (show (CleanList.program (0 : Basis 0 0) 0 0 0 0 0 [0,0,0] [0,0]).length = 1 by decide)
    rw [eq,show x = 0 from funext (fun i => Fin.elim0 i)]
  have endEq : c.endAt = 285 := by
    rw [c.end_eq]
    change 258 + cells 0 0 2 3 c.survivors.length = 285
    rw [zero_stride]
    have le : c.survivors.length = 2 := by
      change (CleanList.survivors (0 : Basis 0 0) 0 [0,0,0] [0,0]
        (CleanList.cap (0 : Basis 0 0) 0 0)).length = 2
      decide
    rw [le]
  have regs := h.entry.args
  refine ⟨s,z,k,?_,?_,?_,e.law,e.pc.trans (by rw [pc]),e.out.count.trans ?_,
    e.out.rows.trans one,e.out.next.trans (congrArg Nat.cast endEq)⟩
  · exact regs.number
  · exact regs.count
  · exact regs.free
  · rw [one]; rfl

#print axioms empty
#print axioms signed
#print axioms zero_stride
#print axioms many_calls
#print axioms sparse128
#print axioms duplicates

end CVPRelease.FinishRate.Test
