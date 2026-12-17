import ExactCVP.ReleaseCorrFrameBoundary

/-! # Two calls on one dirty arena, exercising a genuine improvement -/

namespace CVPRelease.CorrFrame

open LinftySVP.Algorithm (State run)
open LinftySVP.Algorithm.Structured (At)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open Correction (caller at_pad)
open CVP.ResidentFuel (result)
open CVP.FixedMoves (index advance correct move walk)
open CVPBase.Distance (squared)

private noncomputable def basis : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ => 1
private def start : Fin 1 → ℤ := fun _ => -2
private def delta : Fin 1 → ℤ := fun _ => -1

private theorem progress :
    walk basis 0 [delta] start 1 = 0 ∧
    (correct basis 0 [delta] 1 start).1 = none ∧
    (correct basis 0 [delta] 1 0).1 = some 0 := by
  have best := CVP.FixedMoves.advance_le basis 0 [delta] start delta (by simp)
  have zero : advance basis 0 [delta] start = 0 := by
    have h : ((advance basis 0 [delta] start 0 : ℤ) : ℚ)^2 ≤ 0 := by
      simpa [squared, basis, move, start, delta] using best
    have z := sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
    funext i
    have eq : i = 0 := Subsingleton.elim _ _
    rw [eq]
    exact_mod_cast z
  have improve : index basis 0 [delta] start ≠ 0 := by
    intro stop
    have eq := (CVP.FixedMoves.stationary_iff basis 0 [delta] start).mpr stop
    rw [zero] at eq
    have bad := congrFun eq 0
    norm_num [start] at bad
  have stationary : index basis 0 [delta] 0 = 0 := by
    apply (CVP.FixedMoves.chosen_spec basis 0 [delta] 0).stop.mpr
    intro u _
    simp [squared, sq_nonneg]
  exact ⟨zero, by simp [correct, improve], by simp [correct, stationary]⟩

/-- A cap-one call commits -2 to 0 but returns failure. Its successor
certifies 0, with no reset. The interval includes previous high data
whenever `base` exceeds 258. The write prefix covers both calls. -/
theorem double_high {base : ℕ} (high : 258 ≤ base) (clock peak : ℕ) (f : ℕ → ℤ) :
    let P := List.replicate 11 (.halt : LinftySVP.Algorithm.Instr) ++ (caller 11 ++ caller 143)
    let M := 2+(base-30)+1
    let p := CVP.ResidentPack.cp 1 M
    let dst := (CVP.ResidentPack.layout 1 1 M).coeff
    ∃ s z y : State, ∃ k j, s.pc = 11 ∧ s.time = clock ∧ s.peak = peak ∧
      s.mem p = -2 ∧ s.mem (base+2+8) = f (base+2+8) ∧ s.mem (base+2+9) = f (base+2+9) ∧
      run P k s = PMF.pure z ∧ z.pc = 143 ∧ z.mem 3 = -1 ∧ z.mem p = 0 ∧
      result 1 p z.mem = none ∧ run P (k+j) s = PMF.pure y ∧ y.pc = 275 ∧
      y.halted = false ∧ y.mem 28 = 1 ∧ y.mem 3 = 0 ∧ result 1 p y.mem = some 0 ∧
      WritePrefix P s (k+j) (footprint base 2 1 dst p) ∧
      ∀ q ≤ k+j, ∀ b ∈ (run P q s).support, ∀ i, 30 ≤ i → i < base → b.mem i = f i := by
  intro P M p dst
  have place : At P 11 (caller 11 ++ caller 143) := at_pad _ _
  obtain ⟨s, z, k, pc, time, top, _, _, dirty, ready, room, call, _, _⟩ :=
    dirty_run place.left (base := base) (by omega) basis 0 start [delta] 1 clock peak f
  have exitPC : z.pc = 143 := by rw [call.pc, pc]
  have next : At P z.pc (caller z.pc) := by
    rw [exitPC]
    have right := place.right
    rw [Correction.caller_length] at right
    exact right
  obtain ⟨j, y, second, law, writes, last, cap⟩ := call.again room next
  obtain ⟨step, failed, yes⟩ := progress
  have cur := call.current
  rw [step] at second cur
  have hi : base+2+9 < dst := room
  have hp : dst ≤ p := (Nat.le_add_right ..).trans ready.high
  refine ⟨s, z, y, k, j, pc, time, top, ready.input.source.current 0,
    dirty.work _ le_rfl (by change base+2+8 < p; omega),
    dirty.work _ (by change base+2+8 ≤ _; omega) (hi.trans_le hp),
    call.law, exitPC, by rw [call.tag, failed]; rfl, congrFun cur 0,
    call.outcome.trans failed, law, by rw [last, pc], second.live, cap, ?_,
    second.outcome.trans yes, writes, ?_⟩
  · rw [second.tag, yes]; rfl
  · intro q hq b hb i lo lt
    exact (writes.frame q hq b hb i (gap_outside ready lo lt)).trans (dirty.prior i lo lt)

end CVPRelease.CorrFrame

#print axioms CVPRelease.CorrFrame.double_high
