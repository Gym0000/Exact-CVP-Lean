import ExactCVP.ReleaseRouteKeyFields

/-!
# Scalar keys for a single layer

The row interface needs no global depth parameter. It selects the radix from
the remaining depth and the number of groups. In the circular inventory this
is the same radix for all layers. Correctness needs only a common depth,
and the code width is independent of the magnitude of the input coordinates.
-/

namespace CVPRelease.RouteKey

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream
open LinftySVP.Algorithm (addressBits)

variable {d m n N J : ℕ}

section Codes

variable (M : Maps (15*d) m) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)

/-- A row with current digit a and residual middle path ds. The root digit r
is still unspent. The side of a is for matching, never for grouping. -/
def midCode (r a : Digit N) (ds : List (Digit N)) (x : Vec n) : ℕ :=
  packMid (ds.length + 1) (r, ds, a.1, vectorKey M order (ds.length + 1) x)

/-- At the root only the group and ordinary parity are used. -/
def rootCode (g : Fin N) (x : Vec n) : ℕ := packRoot 0 (g, digits 2 x)

/-- Read a root code directly from a record. -/
def directCode (p : Record N (Vec n)) : ℕ := rootCode p.rootDigit.1 p.value

theorem midCode_side (r : Digit N) (g : Fin N) (s t : Bool) (ds : List (Digit N)) (x : Vec n) :
    midCode M order r (g, s) ds x = midCode M order r (g, t) ds x := rfl

theorem directCode_side (g : Fin N) (s t : Bool) (ds : List (Digit N)) (x : Vec n) :
    directCode ⟨(g, s), ds, x⟩ = directCode ⟨(g, t), ds, x⟩ := rfl

theorem rootCode_eq_iff (g h : Fin N) (x y : Vec n) :
    rootCode g x = rootCode h y ↔ (g, digits 2 x) = (h, digits 2 y) :=
  packRoot_eq_iff (k := (g, digits 2 x)) (t := (h, digits 2 y))
    (fits_parity 0 N x) (fits_parity 0 N y)

/-- The scalar separates exactly the components of a middle key, without
assuming anything about the source of the two payloads. -/
theorem midCode_components (r a s c : Digit N) {ds es : List (Digit N)}
    (len : ds.length = es.length) (x y : Vec n) :
    midCode M order r a ds x = midCode M order s c es y ↔
      r = s ∧ ds = es ∧ a.1 = c.1 ∧
        vectorKey M order (ds.length + 1) x = vectorKey M order (es.length + 1) y := by
  unfold midCode
  rw [← len]
  rw [packMid_eq_iff len (fits_vectorKey M order le_rfl N x) (fits_vectorKey M order le_rfl N y)]
  simp only [Prod.mk.injEq]

end Codes

section ActualTree

variable {L : Type*} [AddCommGroup L]
    (e : L ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ)) (M : Maps (15*d) m)
    (b : L ≃+ Vec n) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)
    (compat : ∀ z i, e z (order i) = b z i)

/-- The actual root rule is independent of the shear and coordinate compatibility. -/
theorem directCode_eq (p : Record N (Vec n)) :
    directCode p = packRoot 0 (direct (CircleTree.rules e M b order) p).1 := rfl

theorem directCode_eq_iff (p q : Record N (Vec n)) :
    directCode p = directCode q ↔
      (direct (CircleTree.rules e M b order) p).1 =
        (direct (CircleTree.rules e M b order) q).1 :=
  rootCode_eq_iff p.rootDigit.1 q.rootDigit.1 p.value q.value

include compat

theorem midCode_eq_enter (r a : Digit N) (ds : List (Digit N)) (x : Vec n) :
    midCode M order r a ds x =
      packMid (ds.length + 1) (enter (CircleTree.rules e M b order) r a ds x).1 := by
  rw [midCode, vectorKey_eq_rules e M b order compat]
  rfl

/-- At fixed depth there are neither false matches nor missed matches for
the complete key of the actual dictionary operation. -/
theorem midCode_eq_iff (r a s c : Digit N) {ds es : List (Digit N)}
    (len : ds.length = es.length) (x y : Vec n) :
    midCode M order r a ds x = midCode M order s c es y ↔
      (enter (CircleTree.rules e M b order) r a ds x).1 =
        (enter (CircleTree.rules e M b order) s c es y).1 := by
  rw [midCode_components M order r a s c len, vectorKey_eq_rules e M b order compat,
    vectorKey_eq_rules e M b order compat]
  simp only [enter, Prod.mk.injEq]

end ActualTree

section Width

variable (M : Maps (15*d) m) (order : Fin n ≃ Fin (15*d) ⊕ Fin m)

/-- Every multiply-add while packing a valid key lies within the same
field-count bound as the finished scalar. -/
theorem fields_step_width (rs : List (Digit N)) (g : Fin N) {v : Vec n} (hv : Fits J N v)
    {a : ℕ} {ys : List ℕ} (sub : (a :: ys).Sublist (fields rs g v)) :
    let B := radix J N
    let W := (rs.length + 1 + n) * fieldBits J N
    addressBits a ≤ fieldBits J N ∧ addressBits (pack B ys) ≤ ys.length * fieldBits J N ∧
      addressBits (B * pack B ys) ≤ W ∧ addressBits (a + B * pack B ys) ≤ W := by
  rw [← fields_length rs g v]
  exact pack_step_width (l := fieldBits J N) (fields_lt rs g hv) sub

theorem midCode_width (r a : Digit N) (ds : List (Digit N)) (x : Vec n) :
    addressBits (midCode M order r a ds x) ≤
      (ds.length + 2 + n) * fieldBits (ds.length + 1) N :=
  packMid_width (k := (r, ds, a.1, vectorKey M order (ds.length + 1) x))
    (fits_vectorKey M order le_rfl N x)

theorem rootCode_width (g : Fin N) (x : Vec n) :
    addressBits (rootCode g x) ≤ (1 + n) * fieldBits 0 N :=
  packRoot_width (k := (g, digits 2 x)) (fits_parity 0 N x)

/-- Polynomial in depth, dimension and group address width for arbitrary N. -/
theorem midCode_polynomial (r a : Digit N) {ds : List (Digit N)}
    (hj : ds.length + 1 ≤ J) (x : Vec n) :
    addressBits (midCode M order r a ds x) ≤ (J + 1 + n) * (addressBits N + J + 1) := by
  apply (midCode_width M order r a ds x).trans
  exact Nat.mul_le_mul (by omega) ((fieldBits_le ..).trans (by omega))

theorem rootCode_polynomial (g : Fin N) (x : Vec n) :
    addressBits (rootCode g x) ≤ (1 + n) * (addressBits N + 1) :=
  (rootCode_width g x).trans (Nat.mul_le_mul_left _ (fieldBits_le 0 N))

/-- Specialization to the inventory used by CircleTree.Slots. -/
theorem midCode_four (r a : Digit (4^J)) {ds : List (Digit (4^J))}
    (hj : ds.length + 1 ≤ J) (x : Vec n) :
    addressBits (midCode M order r a ds x) ≤ (J + 1 + n) * (2*J + 1) := by
  have h := midCode_width M order r a ds x
  rw [fieldBits_four hj] at h
  exact h.trans (Nat.mul_le_mul_right _ (by omega))

theorem rootCode_four (g : Fin (4^J)) (x : Vec n) :
    addressBits (rootCode g x) ≤ (1 + n) * (2*J + 1) := by
  simpa only [fieldBits_four (Nat.zero_le J)] using rootCode_width g x

end Width

end CVPRelease.RouteKey
