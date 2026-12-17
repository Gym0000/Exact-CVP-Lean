import ExactCVP.ReleaseWireFields

/-!
# Identifying the input from its public bits

The first two integer fields determine the shape before we need to split
the array from the target. No rank or nonemptiness condition is needed.
-/

namespace CVPRelease.Wire

open Spec

variable {m n p r : ℕ}

/-- Reading the dimension header is independent of the rest of the fields. -/
theorem basisFields_dimensions {B : Basis m n} {C : Basis p r} {xs ys : List ℤ}
    (h : basisFields B ++ xs = basisFields C ++ ys) : m = p ∧ n = r := by
  obtain ⟨hm, tail⟩ := List.cons.inj h
  exact ⟨Int.ofNat_inj.mp hm, Int.ofNat_inj.mp (List.cons.inj tail).1⟩

theorem svpBits_injective : Function.Injective (svpBits (m := m) (n := n)) :=
  fun _ _ h => basisFields_injective (encode_injective h)

theorem svpBits_dimensions {B : Basis m n} {C : Basis p r}
    (h : svpBits B = svpBits C) : m = p ∧ n = r :=
  basisFields_dimensions (B := B) (C := C) (xs := []) (ys := [])
    (congrArg (· ++ []) (encode_injective h))

/-- Equality of raw CVP inputs implies equality of both dimensions, even for empty arrays. -/
theorem cvpBits_dimensions {B : Basis m n} {C : Basis p r}
    {t : Fin m → ℚ} {u : Fin p → ℚ} (h : cvpBits B t = cvpBits C u) :
    m = p ∧ n = r :=
  basisFields_dimensions (B := B) (C := C) (encode_injective h)

/-- At fixed shape, splitting at the known field count recovers both arguments. -/
theorem cvpBits_injective {B C : Basis m n} {t u : Fin m → ℚ}
    (h : cvpBits B t = cvpBits C u) : B = C ∧ t = u := by
  have len := (basisFields_length B).trans (basisFields_length C).symm
  obtain ⟨matrix, target⟩ := List.append_inj (encode_injective h) len
  exact ⟨basisFields_injective matrix, List.ofFn_injective (fractions_injective target)⟩

/-- The uncurried input encoder is injective on each rectangular shape. -/
theorem cvpBits_uncurry_injective :
    Function.Injective (Function.uncurry (cvpBits (m := m) (n := n))) := by
  intro x y h
  obtain ⟨matrix, target⟩ := cvpBits_injective (B := x.1) (C := y.1) (t := x.2) (u := y.2) h
  exact Prod.ext matrix target

/-- With no common shape assumed, the arrays and targets agree after identifying the indices. -/
theorem cvpBits_recover {B : Basis m n} {C : Basis p r}
    {t : Fin m → ℚ} {u : Fin p → ℚ} (h : cvpBits B t = cvpBits C u) :
    m = p ∧ n = r ∧ HEq B C ∧ HEq t u := by
  obtain ⟨rfl, rfl⟩ := cvpBits_dimensions h
  obtain ⟨rfl, rfl⟩ := cvpBits_injective h
  exact ⟨rfl, rfl, HEq.rfl, HEq.rfl⟩

end CVPRelease.Wire
