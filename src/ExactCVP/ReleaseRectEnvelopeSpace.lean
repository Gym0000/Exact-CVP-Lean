import ExactCVP.ReleaseRectEnvelopeInputs

/-! # A bound on the actual clean tail, uniform over the online traversal -/
namespace CVPRelease.RectEnvelope

open CVP.Parameters (Schedule Cost HasRate block)
open LinftySVP.Algorithm (Program State)
open LinftySVP.Algorithm.Structured (SameOutside)
open RectSetup (Bank rowWidth)
open GroupSlice (magnitudeBits magnitudeBits_eq)
open WalkFinish (sum_size product_size)
open LinkRate (const_rate scale_rate rank_rate)
open CVPRelease.Flow (Exit)

variable {m n a b v q g w U F i : ℕ} {c : Schedule}
  {C : Twice.Cleared m n} {R : Twice.Tables n a b v} {D : RecoverRows.Arrays n a b q}
  {h : Spec.Coeff n} {p : Bank} {s : State} {Z : Program}

/-- Maximum allocation per rectangle, including the caller's reservation,
the answer row, and an arena for all tiles. No old address occurs here. -/
def capacity (c : Schedule) (n m g w : ℕ) :=
  let L := Meter.limit c n
  let N := Nat.pow 2 (block n)
  let height := TilePrice.heightBound (2 * projected n g w + 2 + magnitudeBits m) (magnitudeBits N)
  66 + n + L * L * L * Dock.bank (FullTile.base 0 N m) N height

theorem capacity_eq (c : Schedule) (n m g w : ℕ) :
    let L := Meter.limit c n
    capacity c n m g w =
      66 + n + L * L * L * Arena.stride (2 ^ block n) m (projected n g w) := by
  simp only [capacity, magnitudeBits_eq, Nat.pow_eq, Arena.stride, Edge.accWidth]

/-- A bit bound valid even at the last return. U bounds the bit length
of the initial frontier, and need not bound the frontier itself. -/
def cursorBits (c : Schedule) (n m g w U : ℕ) :=
  U + magnitudeBits (Meter.limit c n) + magnitudeBits (capacity c n m g w) + 1

theorem cursorBits_eq (c : Schedule) (n m g w U : ℕ) :
    cursorBits c n m g w U = U + (Meter.limit c n).size + (capacity c n m g w).size + 1 := by
  simp only [cursorBits, magnitudeBits_eq]

theorem stride_le {x y : ℕ} (hxy : x ≤ y) (N m : ℕ) :
    Arena.stride N m x ≤ Arena.stride N m y := by
  apply (Dock.addresses_mono le_rfl le_rfl _).2.2
  unfold TilePrice.heightBound Edge.accWidth
  gcongr

theorem capacity_ge (c : Schedule) (n m g w : ℕ) : 66 + n ≤ capacity c n m g w :=
  Nat.le_add_right ..

theorem maximum_le (counts : Counts c n a b v q)
    (width : rowWidth C R h ≤ projected n g w) (reserve : p.free ≤ F + 66) :
    Arena.maximum (p.search n) a b v (2^block n) m (rowWidth C R h) ≤
      F + capacity c n m g w := by
  simp only [Arena.maximum, Bank.search, capacity_eq, ← Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add_right reserve _)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul counts.mid counts.diff) counts.other)
      (stride_le width _ _))

/-- The frame, pointer word and clean suffix are for the very same
physical outcome. The caller may use zero to 66 words before setup. -/
theorem frontier {y : Exit (RecoverRows.Answer a b v n)}
    (result : RectSetup.Result Z p C D R h s y)
    (counts : Counts c n a b v q) (data : C.Bounded g) (words : RecoverRows.Width D R h w)
    (ids : RecoverRows.Represents D R) (reserve : p.free ≤ F + 66) :
    ∃ next : ℕ, y.state.mem 111 = (next : ℤ) ∧ p.free + n ≤ next ∧
      next ≤ F + capacity c n m g w ∧ Guest.Clean next y.state.mem ∧
      SameOutside (RectSetup.changes p next) s.mem y.state.mem := by
  obtain ⟨next, ptr, lo, hi, clean, frame⟩ := result.frontier
  exact ⟨next, ptr, lo, hi.trans (maximum_le counts (widths data ids words).1 reserve),
    clean, frame⟩

theorem count_size (c : Schedule) (n : ℕ) : (Meter.limit c n).size ≤ n + 10 := by
  rw [Meter.limit, Nat.pow_eq, show (512 : ℕ) = 2^9 by decide, ← pow_add, Nat.size_pow]
  omega

theorem capacity_size (c : Schedule) (n m g w : ℕ) :
    (capacity c n m g w).size ≤
      3 * (n + 10) + 12 * (n + m + 1) + 6 * projected n g w + n + 46 := by
  let L := Meter.limit c n
  let S := Arena.stride (2 ^ block n) m (projected n g w)
  have ls : L.size ≤ n + 10 := count_size c n
  have rank : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have dim : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  have side : (2 ^ block n : ℕ).size ≤ n + m + 1 := by
    rw [Nat.size_pow]
    have : block n ≤ n := Nat.div_le_self ..
    omega
  have stride : S.size ≤ 12 * (n + m + 1) + 6 * projected n g w + 37 :=
    Arena.stride_size side (by omega)
  have prod := product_size (L*L*L) S
  have cube := product_size (L*L) L
  have sq := product_size L L
  have head : (66+n).size ≤ max 7 n.size + 1 := sum_size 66 n
  rw [capacity_eq]
  change (66+n+L*L*L*S).size ≤ _
  exact (sum_size _ _).trans (by omega)

theorem count_size_rate (c : Schedule) :
    HasRate (fun n _ => (Meter.limit c n).size) 0 :=
  (rank_rate.add (const_rate 10)).mono fun n _ => count_size c n

theorem capacity_size_rate (c : Schedule) {M G W : Cost}
    (hm : HasRate M 0) (hg : HasRate G 0) (hw : HasRate W 0) :
    HasRate (fun n j => (capacity c n (M n j) (G n j) (W n j)).size) 0 := by
  have a := scale_rate 3 (rank_rate.add (const_rate 10))
  have b := scale_rate 12 ((rank_rate.add hm).add (const_rate 1))
  have d := scale_rate 6 (projected_rate hg hw)
  exact ((((a.add b).add d).add rank_rate).add (const_rate 46)).mono
    fun _ _ => capacity_size ..

theorem cursorBits_rate (c : Schedule) {M G W U : Cost}
    (hm : HasRate M 0) (hg : HasRate G 0) (hw : HasRate W 0) (hu : HasRate U 0) :
    HasRate (fun n j => cursorBits c n (M n j) (G n j) (W n j) (U n j)) 0 := by
  simp only [cursorBits_eq]
  exact ((hu.add (count_size_rate c)).add (capacity_size_rate c hm hg hw)).add (const_rate 1)

/-- Apply the bit estimate only after summing allocations. -/
theorem cursor_le {base endAt : ℕ} (start : base.size ≤ U)
    (bound : endAt ≤ base + Meter.limit c n * capacity c n m g w) :
    endAt.size ≤ cursorBits c n m g w U := by
  refine (Nat.size_le_size bound).trans ((sum_size ..).trans ?_)
  have := product_size (Meter.limit c n) (capacity c n m g w)
  rw [cursorBits_eq]
  omega

theorem entry_le {base : ℕ} (start : base.size ≤ U)
    (used : i < Meter.limit c n) (pos : F ≤ base + i * capacity c n m g w)
    (reserve : p.free ≤ F + 66) : p.free.size ≤ cursorBits c n m g w U := by
  apply cursor_le start
  have room := Nat.mul_le_mul_right (capacity c n m g w) used
  rw [Nat.succ_mul] at room
  have := capacity_ge c n m g w
  omega

#print axioms capacity
#print axioms cursorBits
#print axioms capacity_eq
#print axioms cursorBits_eq
#print axioms stride_le
#print axioms capacity_ge
#print axioms count_size
#print axioms count_size_rate
#print axioms maximum_le
#print axioms frontier
#print axioms capacity_size
#print axioms capacity_size_rate
#print axioms cursorBits_rate
#print axioms cursor_le
#print axioms entry_le

end CVPRelease.RectEnvelope
