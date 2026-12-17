import ExactCVP.ReleaseCorrectionRepeat

/-! # Boundary theorems for the physical executions -/

namespace CVPRelease.Correction

open LinftySVP.Algorithm (Program State Memory run)
open LinftySVP.Algorithm.Structured (At)
open CVP.FixedMoves (correct index advance move walk)
open CVP.ResidentRound (point)
open CVP.ResidentFuel (result)
open CVPBase.Distance.Rows (Layout)

variable {m n base cp up cap k : ℕ} {l : Layout} {s z : State} {P : Program}
    {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c : Fin n → ℤ}
    {us : List (Fin n → ℤ)}

/-- The empty budget takes exactly the seven instructions of the exit path. -/
theorem zero_cap (place : At P s.pc (code s.pc)) (live : s.halted = false)
    (h : Ready B t c us l base cp up s.mem) (fuel : s.mem (base+count us+8) = 0) :
    ∃ z, Returned P s B t c us l base cp up 0 7 z ∧ z.mem 3 = -1 ∧
      result n cp z.mem = none ∧ point n cp z.mem = c := by
  obtain ⟨k, z, all⟩ := uniform (cap := 0) live h fuel
  have r := all _ (image_at s.pc)
  have lim : k ≤ 7 := by simpa [CVP.ResidentFuel.stepBound] using r.duration
  have pos := placed (image_at s.pc)
  obtain ⟨u, path, _⟩ := CVP.ResidentFuel.exhausted (N := count us) pos.left.left
    (CVP.ResidentFuel.bounds s.pc _ 0 h.low) h.input.source.header.table
    h.input.source.header.length (Nat.succ_pos _) fuel
  have eq : k = 7 := by
    by_contra ne
    obtain ⟨v, _, law, _, fetch, ok, _⟩ := path_trace path (s := s) rfl rfl live k (by omega)
    obtain rfl := pure_eq (law.symm.trans r.law)
    have := (image_fetch fetch ok).2.1
    have := r.pc
    omega
  subst k
  obtain ⟨tag, _, none⟩ := r.failure rfl
  exact ⟨z, all P place, tag, none, r.current⟩

/-- A stationary pass consumes the last word and still succeeds. -/
theorem empty_moves (r : Called P s B t c [] l base cp up (cap+1) k z) :
    z.mem 3 = 0 ∧ result n cp z.mem = some c ∧ z.mem (base+1+8) = ↑cap := by
  obtain ⟨out, tag, fuel⟩ := r.result_eq
  have stop : index B t [] c = 0 := rfl
  simp only [correct, stop, ↓reduceIte, reduceCtorEq, Nat.add_sub_cancel] at out tag fuel
  exact ⟨tag, out, fuel⟩

/-- Zero rows and columns, a negative counter, a nonzero entry and an
incoming peak below the live footprint. No point word exists to be read. -/
theorem empty_layout :
    ∃ s z : State, ∃ k, s.pc = 37 ∧ s.time = 19 ∧ s.peak = 0 ∧ s.mem 39 = -23 ∧
      run (List.replicate 37 .halt ++ caller 37) k s = PMF.pure z ∧ z.pc = 169 ∧
      z.halted = false ∧ z.mem 3 = 0 ∧ z.mem 39 = 0 ∧ z.mem 28 = 1 ∧
      result 0 (CVP.ResidentPack.cp 0 2) z.mem = some 0 := by
  obtain ⟨u, h, room, reg, dirty, _⟩ :=
    padded (0 : Matrix (Fin 0) (Fin 0) ℚ) 0 0 [] 1 (-23) 777
  let s : State := ⟨37, u, false, 19, 0⟩
  obtain ⟨k, z, call⟩ := caller_run (s := s) (at_pad _ _) rfl h room reg
  obtain ⟨tag, out, left⟩ := empty_moves (cap := 0) call
  exact ⟨s, z, k, rfl, rfl, rfl, dirty, call.law, call.pc, call.live, tag, left,
    call.permanent, out⟩

/-- The case of a nonzero move on the last pass distinguishes a returned
point from an accepted record. -/
theorem last_improvement (r : Called P s B t c us l base cp up (cap+1) k z)
    (moveLast : index B t us (walk B t us c cap) ≠ 0) :
    z.mem 3 = -1 ∧ result n cp z.mem = none ∧ z.mem (base+count us+8) = 0 ∧
    point n cp z.mem = walk B t us c (cap+1) := by
  have fail := CVP.FixedMoves.correct_last B t us c cap
  rw [ite_eq_right moveLast] at fail
  obtain ⟨out, tag, fuel⟩ := r.result_eq
  refine ⟨by rw [tag, fail]; rfl, out.trans fail, ?_, r.current⟩
  obtain ⟨_, _, _, cases⟩ := CVP.FixedMoves.correct_spec B t us c (cap+1)
  rcases cases with ⟨_, eq⟩ | ⟨_, _, eq⟩
  · simpa [eq] using fuel
  · simp [eq] at fail

private noncomputable def unitBasis : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ => 1
private def two : Fin 1 → ℤ := fun _ => 2
private def one : Fin 1 → ℤ := fun _ => 1

private theorem improves :
    index unitBasis 0 [one] two ≠ 0 ∧ advance unitBasis 0 [one] two = 0 ∧
    index unitBasis 0 [one] 0 = 0 := by
  have ne : index unitBasis 0 [one] two ≠ 0 := by
    intro zero
    have le := (CVP.FixedMoves.chosen_spec unitBasis 0 [one] two).stop.mp zero one (by simp)
    norm_num [CVPBase.Distance.squared, unitBasis, two, move, one] at le
  have lt := (List.getElem?_eq_some_iff.mp
    (CVP.FixedMoves.chosen_spec unitBasis 0 [one] two).found).choose
  simp only [List.length_cons, List.length_nil] at lt
  have idx : index unitBasis 0 [one] two = 1 := by omega
  refine ⟨ne, ?_, ?_⟩
  · funext i
    norm_num [advance, CVP.FixedMoves.chosen, idx, move, two, one]
  · apply (CVP.FixedMoves.chosen_spec unitBasis 0 [one] 0).stop.mpr
    intro y _
    simp [CVPBase.Distance.squared, unitBasis, sq_nonneg]

/-- First cap-one call improves 2 to 0 and fails. A second cap-one call
immediately confirms 0. Both calls execute in one unchanged host. -/
theorem double_call (clock peak : ℕ) (dirty spill : ℤ) :
    let P := List.replicate 11 (.halt : LinftySVP.Algorithm.Instr) ++ (caller 11 ++ caller 143)
    let cp := CVP.ResidentPack.cp 1 3
    ∃ s z y : State, ∃ k j, s.time = clock ∧ s.peak = peak ∧ s.pc = 11 ∧
      s.mem 40 = dirty ∧ s.mem 41 = spill ∧ s.mem cp = 2 ∧
      run P k s = PMF.pure z ∧ z.pc = 143 ∧ z.mem 3 = -1 ∧ z.mem cp = 0 ∧
      result 1 cp z.mem = none ∧ z.mem 28 = 1 ∧
      run P (k+j) s = PMF.pure y ∧ y.pc = 275 ∧ y.halted = false ∧
      y.mem 3 = 0 ∧ result 1 cp y.mem = some 0 ∧ y.mem 28 = 1 := by
  intro P cp
  obtain ⟨u, h, room, reg, old, saved⟩ := padded unitBasis 0 two [one] 1 dirty spill
  let s : State := ⟨11,u,false,clock,peak⟩
  have place : At P 11 (caller 11 ++ caller 143) := at_pad _ _
  obtain ⟨k, z, call⟩ := caller_run (s := s) (P := P) place.left rfl h room reg
  obtain ⟨ne, changePoint, stationary⟩ := improves
  obtain ⟨tag, none, _, current⟩ := last_improvement (cap := 0) call ne
  have tz : z.pc = 143 := call.pc
  have second : At P z.pc (caller z.pc) := by
    have right := place.right
    rw [caller_length] at right
    rw [tz]; exact right
  obtain ⟨j, y, next, law, _, pc, keep⟩ := call.again room second
  have step : walk unitBasis 0 [one] two 1 = 0 := changePoint
  rw [step] at next current
  obtain ⟨yes, success, _⟩ := next.result_eq
  have ok : correct unitBasis 0 [one] 1 0 = (some 0, 1) := by simp [correct, stationary]
  rw [ok] at yes success
  exact ⟨s, z, y, k, j, rfl, rfl, rfl, old, saved, h.input.source.current 0, call.law, tz, tag,
    congrFun current 0, none, call.permanent, law, pc, next.live, by simpa using success, yes, keep⟩

end CVPRelease.Correction
#print axioms CVPRelease.Correction.zero_cap
#print axioms CVPRelease.Correction.empty_layout
#print axioms CVPRelease.Correction.double_call
