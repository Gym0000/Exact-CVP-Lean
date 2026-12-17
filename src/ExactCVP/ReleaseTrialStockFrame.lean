import ExactCVP.ReleaseTrialTable
import ExactCVP.ReleaseNextTurn
import ExactCVP.ReleaseGridInput
import ExactCVP.ReleaseTurnWinner
import ExactCVP.ReleaseOrientRelease
import ExactCVP.ReleaseInputBounds

/-! # The protected interval and the actual frames before trial dispatch -/

namespace CVPRelease.TrialStock

open LinftySVP.Algorithm (Memory State Program)
open RSA.RAM.Lib (WordsAt)
open CVP.Parameters (Schedule Cost Fits HasRate cold hot labels)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open Edge (TableAt RowAt)
open TrialTable (coldPairs hotPairs copies total)
open GridSwitch (upperBase next)

variable {m n F X : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {s : State} {u v : Memory}

/-- Exactly the low inputs retained across allocation. The current free
pointer is supplied separately and may advance. -/
def Live (i : ℕ) : Prop :=
  i = 105 ∨ i = 115 ∨ 119 ≤ i ∧ i ≤ 127 ∨ i = 131 ∨ i = 132 ∨
  i = 150 ∨ i = 151 ∨ 220 ≤ i ∧ i ≤ 224 ∨ i = 231 ∨ 239 ≤ i ∧ i ≤ 245

instance (i : ℕ) : Decidable (Live i) := by unfold Live; infer_instance

structure Frame (F : ℕ) (u v : Memory) : Prop where
  port : ∀ i, Live i → v i = u i
  high : ∀ i, 265 ≤ i → i < F → v i = u i

theorem Frame.refl (F : ℕ) (u : Memory) : Frame F u u :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem Frame.trans {w : Memory} (h : Frame F u v) (g : Frame F v w) : Frame F u w :=
  ⟨fun i hi => (g.port i hi).trans (h.port i hi),
   fun i lo hi => (g.high i lo hi).trans (h.high i lo hi)⟩

/-- Only fields already meaningful at the exit of the stream loop. -/
def Original (j : ℕ) : Prop :=
  j = 105 ∨ 220 ≤ j ∧ j ≤ 224 ∨ j = 231 ∨ 239 ≤ j ∧ j ≤ 245

instance (j : ℕ) : Decidable (Original j) := by unfold Original; infer_instance

/-- Track the same source through Gram construction, argument setup, two
filter passes and finally the three-word writer. -/
theorem source (h : TrialTable.Ready c A t x us s) :
    ∃ a f r, GridInput.Input c A t x us a f r ∧
      f ≤ (s.mem 131).toNat ∧
      (∀ j, Original j → s.mem j = r.mem j) ∧ FlagBank.Before f r.mem s.mem := by
  obtain ⟨p,hp,_,base,fr,_⟩ := h.previous
  obtain ⟨v,b,ready,ptr,pass⟩ := hp.previous
  obtain ⟨a,f,r,w,initial,step,phys⟩ := ready.previous
  rw [← base,h.image.out.base,h.image.out.length,Int.toNat_natCast,Int.toNat_natCast] at fr
  have keep := TurnTable.preserved h.image.arrays.frontier fr
  have atX : (s.mem 131).toNat = b := by
    rw [keep.saved 131 (by decide), pass.coldBase,Int.toNat_natCast]
  have mid : f ≤ b := by
    have eq := (phys.frame 212 (by decide)).trans step.pointer
    rw [ptr, Int.natCast_inj] at eq
    rw [eq, RawCache.dest, RawCache.base]
    omega
  have top := (GridSwitch.nextBound (replay A x n).basis c (s.mem 131).toNat).1
  refine ⟨a,f,r,initial,by omega,?_,?_⟩
  · intro j hj
    unfold Original at hj
    exact (keep.saved j (by omega)).trans ((pass.stable j (by omega)).trans
      ((phys.frame j (by rw [GridArgs.mem_writes]; omega)).trans
        (step.saved j (by unfold MoveBank.tracked; omega))))
  · intro j lo hi
    exact (keep.earlier j (by omega) (by omega)).trans
      ((pass.stable j (by omega)).trans ((phys.unchanged j (by omega)).trans (step.old j lo hi)))

/-- The rank test alone forces a long input, even without the asymptotic
schedule bounds. -/
theorem main_wire (main : Regime.main c n = true) (full : LinearIndependent ℚ A.col)
    (t : Fin m → ℚ) : 265 ≤ (cvpBits A t).length + 1 := by
  have dim : n ≤ m := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using full.fintype_card_le_finrank
  have depth := (Regime.runs_iff.mp main).reduction
  have chain := GridArgs.nested c n
  have large := Wire.cvpBits_length_lower A t
  have prod : 7*7 ≤ m*n := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem bases {a : FlagLayout.Bases} (A : Basis m n) (x : Tapes n)
    (lay : FlagLayout.Layout (cvpBits A t).length m n a)
    (high : 265 ≤ (cvpBits A t).length + 1) :
    265 ≤ a.cols ∧ a.cols + (n*m+m) ≤ a.change ∧
    a.change + n*n ≤ CanonGate.start A x a := by
  have low := lay.consumed
  unfold SafeStart.free SafeStart.F₀ SafeStart.a at low
  refine ⟨by omega,lay.matrix,lay.transformation.trans ?_⟩
  unfold CanonGate.start
  apply le_trans _ (BasisGrid.after_le ..)
  rw [BasisGrid.afterRows_eq,BasisGrid.rowBase_eq]
  omega

#print axioms source
#print axioms main_wire
#print axioms bases

end CVPRelease.TrialStock
