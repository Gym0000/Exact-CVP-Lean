import ExactCVP.ReleaseOriginalCastRank

/-!
# Conditioning the original forest on its one shared child

First treat the suffix width as an independent variable. Equality elimination
then reduces the caller's dependent function cast and both row transports
simultaneously, even when the suffix or the split is zero.
-/
namespace CVPRelease.OriginalCast

open Spec (Basis)
open SpineLaw (Rows rank reindex)
open RecPlan (fair)

variable {m n d r : ℕ} {B : Basis m n} {t : Fin m → ℚ} {q : ℚ}

section Monad
variable {M : Type → Type} [Monad M] (bits : RecPlan.SupplyBits M)

/-- The only argument consumed by the continuation is the typed original child. -/
def atSplit (d r : ℕ) (e : 15*d+r = n) (B : Basis m n) (t : Fin m → ℚ)
    (q : ℚ) (a R : ℕ) (C : Rows (rank B q)) : M (Rows n) :=
  roots e <$> Forest.forest (basis e B) t q bits n a R (child e B q C)

theorem bind_cast [LawfulMonad M] (e : 15*d+r = n)
    (B : Basis m n) (t : Fin m → ℚ) (q : ℚ) (a R b : ℕ) :
    (RecPlan.build bits n (b + Regime.logarithm n) B t q >>=
      atSplit bits d r e B t q a R) =
        GeneralForest.castCall bits m d r n e B t q a R b := by
  subst n
  have same : atSplit bits d r rfl B t q a R =
      Forest.forest B t q bits (15*d+r) a R := by
    funext C
    change reindex rfl <$> Forest.forest B t q bits (15*d+r) a R (reindex rfl C) = _
    rw [SpineLaw.reindex_self, SpineLaw.reindex_self, id_map]
    rfl
  rw [same]
  rfl

theorem bind_run [LawfulMonad M] (hd : 15*d ≤ n)
    (B : Basis m n) (t : Fin m → ℚ) (q : ℚ) (a R b : ℕ) :
    (RecPlan.build bits n (b + Regime.logarithm n) B t q >>=
      atSplit bits d (n-15*d) (widen hd) B t q a R) =
        GeneralForest.run bits d B t q a R b := by
  rw [bind_cast, GeneralForest.run, dite_eq_left (widen hd)]

end Monad

/-- Law of the actual root bank at original rank, prior to list cleanup. -/
noncomputable def law (hd : 15*d ≤ n) (B : Basis m n) (t : Fin m → ℚ)
    (q : ℚ) (a : ℕ) (C : Rows (rank B q)) : PMF (Rows n) :=
  (Forest.forest (basis (widen hd) B) t q fair n a (ForestInput.count n 4)
    (child (widen hd) B q C)).map (roots (widen hd))

theorem bind_eq (hd : 15*d ≤ n) (B : Basis m n) (t : Fin m → ℚ) (q : ℚ) (a : ℕ) :
    (RecPlan.build fair n (6 + Regime.logarithm n) B t q).bind (law hd B t q a) =
      GeneralForest.run fair d B t q a (ForestInput.count n 4) 6 :=
  bind_run fair hd B t q a (ForestInput.count n 4) 6

private theorem bind_decode {α β γ : Type} (p : PMF α) (f : α → β) (g : β → PMF γ) :
    p.bind (fun x => g (f x)) = (p.map f).bind g := by
  rw [PMF.bind_map]
  rfl

/-- The same equality with a physical spine's final table as the source. -/
theorem spine_eq (hd : 15*d ≤ n) {back : List (Spine.Frame n)}
    (h : SpineLaw.Agreement B t q (6 + Regime.logarithm n) back) (a : ℕ) :
    (SpineLaw.finalTable fair B t (6 + Regime.logarithm n) back).bind
        (fun rows => law hd B t q a (SpineLaw.read (rank B q) rows)) =
      GeneralForest.run fair d B t q a (ForestInput.count n 4) 6 := by
  exact (bind_decode _ (SpineLaw.read (rank B q)) (law hd B t q a)).trans
    ((congrArg (fun μ => μ.bind (law hd B t q a)) h.typed).trans (bind_eq hd B t q a))

/-- Applying the existing pure postprocessing gives the scheduled list request. -/
theorem list_eq (hd : 15*d ≤ n) (B : Basis m n) (t : Fin m → ℚ)
    (q margin : ℚ) (a : ℕ) (us : Rows n) :
    ((RecPlan.build fair n (6 + Regime.logarithm n) B t q).bind
      (law hd B t q a)).map (CleanList.programByIds B t q margin d a us) =
        GridArgs.listCall B t q margin fair d a (ForestInput.count n 4) us := by
  rw [bind_eq]
  rfl

#print axioms atSplit
#print axioms bind_cast
#print axioms bind_run
#print axioms bind_eq
#print axioms spine_eq
#print axioms list_eq
end CVPRelease.OriginalCast
