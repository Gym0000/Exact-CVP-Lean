import ExactCVP.ReleaseEmitCastForest

/-!
# Pointwise agreement on shared bits

The physical split and order become the ordinary column order. Thus
even a fixed finite tape gives identical rows, with all coordinates of
the tape retained in place.
-/

namespace CVPRelease.EmitCast

open CVP.BinaryFiber (Maps)
open CVP.IntegerAveraging (Vec)
open Front (Bits totalBits)
open SpineLaw (Rows reindex depth)

variable {p k l L : ℕ}

/-- The two arguments of the executable key have the same ordering as
the two arguments of the chronological peel. -/
theorem split (x : Vec (15*0+l)) (i : Fin l) :
    Shear.splitCoeffs x (.inr i : Fin (15*0) ⊕ Fin l) = lower x i := by
  change x (i.natAdd (15*0)) = x (Fin.cast (rank l).symm i)
  exact congrArg x (Fin.ext (Nat.zero_add _))

theorem execute_cast (e : k = l) (d : Front.Split 0 l k) (o : Front.Order 0 l k)
    (hd : ∀ x i, d x (.inr i) = x (Fin.cast e.symm i))
    (ho : ∀ i, o i = Sum.inr (Fin.cast e i))
    (s : Front.Sampler 0 l k L) (a : Bits L → Vec l)
    (hs : ∀ M b, s M b ∘ Fin.cast e.symm = a b) (j w R : ℕ)
    (len : TableRows.tapeBits l j w L R = totalBits 0 l k j w L R)
    (t : Bits (totalBits 0 l k j w L R)) :
    reindex e.symm (Front.execute d o j l w R s t) =
      TableRows.raw (TableRows.standardOrder l) j w R a (t ∘ Fin.cast len) := by
  subst k
  have ds : d = fun x i => x ((TableRows.standardOrder l).invFun i) := by
    funext x i
    cases i with
    | inl i => exact Fin.elim0 i
    | inr i => exact hd x i
  have os : o = (TableRows.standardOrder l).toFun := funext ho
  have sa : s = fun _ => a := funext fun M => funext (hs M)
  rw [SpineLaw.reindex_self, ds, os, sa]
  rfl

theorem physical_raw (s : Front.Sampler 0 l (15*0+l) L) (a : AuxReader.Mark l)
    (ha : a = ⟨L, lower ∘ s (ProjectForest.empty l)⟩) (j w R : ℕ)
    (len : TableRows.tapeBits l j w a.bits R = totalBits 0 l (15*0+l) j w L R)
    (t : Bits (totalBits 0 l (15*0+l) j w L R)) :
    lowerRows (Front.execute Shear.splitCoeffs Shear.splitIndex j l w R s t) =
      TableRows.raw (TableRows.standardOrder l) j w R a.sample (t ∘ Fin.cast len) := by
  subst a
  refine execute_cast (rank l) _ _ split ?_ s _ ?_ j w R len t
  · intro i
    exact (Shear.splitIndex_eq i).trans (order i)
  · intro M b
    rw [TableRows.maps_unique M (ProjectForest.empty l)]
    rfl

variable (B : Spec.Basis p l) (y : Fin p → ℚ) (v target : ℚ) (n : ℕ)
    (child : Rows (l-(Projector.step B v n).cut.val))

theorem tape_length (j w R : ℕ) :
    TableRows.tapeBits l j w (mark B y v n child).bits R =
      totalBits 0 l (15*0+l) j w (prepared B y v n child).count R := by
  rw [count]
  exact congrArg (fun m => totalBits 0 l m j w (prepared B y v n child).count R) (rank l).symm

theorem tape_raw (j w R : ℕ)
    (t : Bits (totalBits 0 l (15*0+l) j w (prepared B y v n child).count R)) :
    lowerRows (Front.execute Shear.splitCoeffs Shear.splitIndex j l w R
        (prepared B y v n child).read t) =
      TableRows.raw (TableRows.standardOrder l) j w R (mark B y v n child).sample
        (t ∘ Fin.cast (tape_length B y v n child j w R)) :=
  physical_raw _ _ (erase_eq B y v n child (ProjectForest.empty l)) _ _ _ _ _

/-- The selected list, with the original joint tape and the real global
minimum, agrees pointwise with the table builder in `RecPlan.emit`. -/
theorem tape (j w q : ℕ)
    (t : Bits (totalBits 0 l (15*0+l) j w (prepared B y v n child).count
      (Cover.repetitions l w q))) :
    let R := Cover.repetitions l w q
    finish B y target n (Front.execute Shear.splitCoeffs Shear.splitIndex j l w R
        (prepared B y v n child).read t) =
      TableRows.buildAt B y target n j w q (mark B y v n child).sample
        (t ∘ Fin.cast (tape_length B y v n child j w R)) := by
  intro R
  rw [finish_eq, tape_raw]
  rfl

variable {M : Type → Type} [Monad M] (bits : RecPlan.SupplyBits M)

theorem supply_cast {α : Type} {a b : ℕ} (e : b = a) (f : Bits a → α) (g : Bits b → α)
    (agree : ∀ x, f x = g (x ∘ Fin.cast e)) : f <$> bits a = g <$> bits b := by
  subst b
  rw [show f = g from funext agree]

/-- Pointwise agreement is sufficient for every lawful supply. No
probability law on the supplied bits is needed in this theorem. -/
theorem program [LawfulMonad M] (q : ℕ) :
    let R := Cover.repetitions l (Regime.pad n) q
    finish B y target n <$> Forest.forest (widen B) y v bits n l R (childRows B v n child) =
      RecPlan.emit bits B y v target n q child := by
  intro R
  let j := depth n (Projector.step B v n).index
  let w := Regime.pad n
  let r := prepared B y v n child
  have rawEq : Forest.forest (widen B) y v bits n l R (childRows B v n child) =
      Front.execute Shear.splitCoeffs Shear.splitIndex j l w R r.read <$>
        bits (totalBits 0 l (15*0+l) j w r.count R) := by
    unfold j
    rw [← depth_eq]
    rfl
  rw [rawEq, Functor.map_map]
  exact supply_cast bits (tape_length B y v n child j w R) _
    (TableRows.buildAt B y target n j w q (mark B y v n child).sample)
    (tape B y v target n child j w q)

#print axioms split
#print axioms execute_cast
#print axioms physical_raw
#print axioms tape_length
#print axioms tape_raw
#print axioms tape
#print axioms program

end CVPRelease.EmitCast
