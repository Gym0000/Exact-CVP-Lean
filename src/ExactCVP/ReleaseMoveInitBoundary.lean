import ExactCVP.ReleaseMoveInitLaw
import ExactCVP.ReleaseMoveInitPrefix

/-! # Physical boundaries over arbitrary old contents -/

namespace CVPRelease.MoveInit

open LinftySVP.Algorithm (Memory Program State run space)
open LinftySVP.Algorithm.Structured (At SameOutside)
open CVPRelease.Flow (Exit)

variable {d p n H : ℕ} {P : Program} {s : State} {A : Spec.Basis d n}
    {μ : PMF (Exit (NetTape.Tape n H))}

/-- Every individual bit assignment occurs on a supported physical return. -/
theorem DrawRun.reaches (g : DrawRun P s p A H μ) (x : NetTape.Tape n H) :
    ∃ y ∈ μ.support, y.value = x ∧ y.state ∈ (run P y.ticks s).support ∧
      MovePlan.Output A (q p n H) y.state.mem (NetTape.prepare A H x) := by
  have seen : x ∈ (μ.map Exit.value).support := by
    rw [g.fair, ← TapeRAM.tapeLaw_fair]
    exact TapeRAM.tapeLaw_mem _
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp seen
  exact ⟨y,hy,rfl,g.segment.physical y hy,(g.paths y hy).result.2.2.1⟩

/-- An explicit caller with arbitrary prefix and continuation. -/
def link (before after : Program) : Program := before ++ code before.length ++ after

theorem link_at (before after : Program) :
    At (link before after) before.length (code before.length) := by
  intro i hi
  rw [link, List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]

namespace Boundary

/-- Only the declared three words are installed over old memory. This
specifies a test input, with no initialization of any output cell. -/
theorem fixture (old : Memory) (before after : Program) (A : Spec.Basis d n)
    (p H time peak : ℕ) (high : 258 ≤ p) :
    ∃ s z μ, s.pc = before.length ∧ s.time = time ∧ s.peak = peak ∧
      (∀ a, a ≠ 210 → a ≠ 211 → a ≠ 212 → s.mem a = old a) ∧
      Site (link before after) s z p n H ∧ DrawRun (link before after) s p A H μ := by
  let m := ((old.update 210 n).update 211 H).update 212 p
  let s : State := ⟨before.length,m,false,time,peak⟩
  have e : Entry s.mem p n H := by
    constructor <;> simp [s,m,Finsupp.update_apply]
  obtain ⟨z,g⟩ := connected high e rfl (link_at before after)
  obtain ⟨μ,h⟩ := g.complete A
  refine ⟨s,z,μ,rfl,rfl,rfl,?_,g,h⟩
  intro a h₁ h₂ h₃
  simp [s,m,Finsupp.update_apply,h₁,h₂,h₃]

/-- At zero height both empty bins still leave the 16-bit offset, the
reservation for every coordinate and the final sign. -/
theorem height_zero (high : 258 ≤ p) (e : Entry s.mem p n 0) (live : s.halted = false)
    (site : At P s.pc (code s.pc)) :
    ∃ z, run P 19 s = PMF.pure z ∧ z.pc = s.pc+25 ∧ At P z.pc (MoveDraw.code z.pc) ∧
      z.mem 21 = 0 ∧ z.mem 22 = 17 ∧ z.mem 23 = (n : ℤ)*17 ∧
      z.mem 201 = 16 + (n : ℤ)*17 + 1 ∧ z.mem 225 = (p : ℤ) + (16 + (n : ℤ)*17 + 1) ∧
      z.mem 226 = z.mem 225 + n ∧ z.mem 228 = z.mem 226 + (n : ℤ)*n := by
  obtain ⟨z,g,pc,_,_,start,loc⟩ := handoff high e live site
  have b : NetTape.binBits 0 = 0 := by decide
  refine ⟨z,g.toPlaced.returned,pc,loc,?_,g.result.stride,?_,?_,?_,?_,?_⟩
  · rw [g.result.bin,b,Nat.cast_zero]
  · simp [g.result.budget,Residue.budget]
  · simp [start.tape.len,NetTape.length_zero]
  · simp [start.res,r,NetTape.length_zero]
  · simp [start.matrix,start.res,q]
  · simp [g.result.frontier,start.matrix,next]

/-- Empty destination intervals and a missing query at every height. -/
theorem rank_zero {A : Spec.Basis d 0} {μ : PMF (Exit (NetTape.Tape 0 H))}
    (g : DrawRun P s p A H μ) (K : NetTape.Service d 0) :
    ((μ.map Exit.state).bind fun t => NetTape.answer K (readPlan A t.mem)) = PMF.pure 0 ∧
    ∀ y ∈ μ.support, y.state.mem 227 = 0 ∧ y.state.mem 225 = y.state.mem 226 ∧
      y.state.mem 226 = y.state.mem 228 ∧
      ∀ a ≥ p + NetTape.length 0 H, y.state.mem a = s.mem a := by
  refine ⟨(g.answer K).trans (NetTape.draw_zero_rank A K H),?_⟩
  intro y hy
  have path := g.paths y hy
  have keep := path.stored.1
  refine ⟨path.result.2.2.2.2.mpr (NetTape.rank_zero A H y.value),
    keep.res.trans keep.matrix.symm, keep.matrix.trans keep.frontier.symm, ?_⟩
  intro a ha
  have high : 258 ≤ p := by obtain ⟨_,_,site,_⟩ := path; exact site.init.high
  exact path.preserved.2 a (by omega) (.inr ha)

/-- Lowest permitted base, no rank and no height, at a nonzero PC.
Both empty regions start at 275. The continuation starts at 347. -/
theorem empty (old : Memory) (A : Spec.Basis d 0) :
    let B := link (List.replicate 11 .halt) [.halt]
    ∃ s z μ, s.pc = 11 ∧ s.time = 37 ∧ s.peak = 0 ∧
      (∀ a, a ≠ 210 → a ≠ 211 → a ≠ 212 → s.mem a = old a) ∧
      run B 19 s = PMF.pure z ∧ z.pc = 36 ∧ z.mem 201 = 17 ∧ z.mem 23 = 0 ∧
      z.mem 225 = 275 ∧ z.mem 226 = 275 ∧ z.mem 228 = 275 ∧
      DrawRun B s 258 A 0 μ ∧ ∀ y ∈ μ.support, y.state.pc = 347 ∧
        y.state.mem 220 = 1 ∧ y.state.mem 227 = 0 ∧ y.state.mem 275 = old 275 := by
  intro B
  obtain ⟨s,z,μ,pc,tm,pk,dirty,g,h⟩ :=
    fixture old (List.replicate 11 .halt) [.halt] A 258 0 37 0 (by decide)
  rw [List.length_replicate] at pc
  have loc : z.pc = s.pc+25 := g.init.pc
  have prep := g.init.result
  refine ⟨s,z,μ,pc,tm,pk,dirty,g.init.toPlaced.returned,by omega,prep.tape.len,prep.budget,
    prep.res,prep.matrix,prep.frontier,h,?_⟩
  intro y hy
  have path := h.paths y hy
  have out := path.result
  have flag := out.2.2.2.2.mpr (NetTape.rank_zero A 0 y.value)
  have active : y.state.mem 220 = 1 := by
    have value := out.2.2.1
    cases eq : NetTape.prepare A 0 y.value with
    | padding => exact False.elim (NetTape.no_padding_zero A y.value eq)
    | rejected | ask => rw [eq] at value; exact value.1
  exact ⟨by rw [out.1,pc],active,flag,(path.preserved.2 275 (by decide) (.inr le_rfl)).trans
    (dirty _ (by decide) (by decide) (by decide))⟩

/-- Crossing the power-of-two boundary increments each bin width. -/
theorem height_boundary (k : ℕ) :
    NetTape.binBits (2^k-1) = k ∧ NetTape.binBits (2^k) = k+1 ∧
    ticks (2^k-1) = 7*k+19 ∧ ticks (2^k) = 7*(k+1)+19 ∧
    NetTape.length n (2^k) = NetTape.length n (2^k-1) + (n+4) := by
  have pos := Nat.two_pow_pos k
  have prev : (2^k-1 : ℕ).size = k := by
    apply Nat.le_antisymm
    · exact Nat.size_le.mpr (by omega)
    · have h := sum_size_succ (2^k-1)
      rw [Nat.sub_add_cancel pos, Nat.size_pow] at h
      omega
  rw [← NetFront.size_eq, ← NetFront.size_eq, length_formula, length_formula, ticks, ticks,
    prev, Nat.size_pow]
  have shift : 2^k+17 = (2^k-1)+17+1 := by omega
  rw [shift,Nat.mul_add n _ 1,Nat.mul_one]
  omega
where
  sum_size_succ (a : ℕ) : (a+1).size ≤ a.size+1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have := Nat.lt_size_self a
    omega

end Boundary

#print axioms link
#print axioms Boundary.fixture
#print axioms Boundary.height_zero
#print axioms Boundary.rank_zero
#print axioms Boundary.empty
#print axioms Boundary.height_boundary
end CVPRelease.MoveInit
