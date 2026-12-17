import ExactCVP.ReleaseRecursiveWidthReader

/-!
# One conditional tape request and its returned table

Lengths count all repetitions before removing duplicates. At most one
mark and one string of routing digits are reserved per arrival. The
coefficient width is independent of both repetition count and confidence.
-/

namespace CVPRelease.RecursiveWidth

open CVP CVP.IntegerAveraging CVP.Parameters LevelBits

variable {p m n b W U V a r : ℕ} {c : CVP.Parameters.Schedule}
    {A : Spec.Basis p m} {t : Fin p → ℚ} {v : ℚ}

/-- Maximum number of raw rows at rank `m`, with the original padding. -/
def rowCap (n b m : ℕ) : ℕ :=
  Cover.repetitions m (Regime.pad n) b * Nat.pow 2 (m+4*Regime.pad n)

theorem rowCap_eq (n b m : ℕ) :
    rowCap n b m = 2^(m+5*Regime.pad n+4) * (m+Regime.pad n+b+1) := by
  rw [rowCap, Nat.pow_eq, Cover.repetitions_eq,
    show m+5*Regime.pad n+4 = (m+4*Regime.pad n)+Regime.pad n+4 by omega,
    pow_add, pow_add]
  ring

theorem rowCap_pos (n b m : ℕ) : 0 < rowCap n b m := by
  rw [rowCap_eq]
  positivity

theorem rowCap_mono (h : r ≤ m) : rowCap n b r ≤ rowCap n b m := by
  rw [rowCap_eq, rowCap_eq]
  gcongr

/-- Only the logarithm of the child length is used by the reader. -/
theorem length_bits {l : ℕ} (hm : m ≤ n) (hl : l ≤ rowCap n b m) :
    ScalarBounds.bits l ≤ 8*n+b+5 := by
  rw [ScalarBounds.bits_eq_size, Nat.size_le]
  refine hl.trans_lt ?_
  rw [rowCap_eq]
  have ht : m+Regime.pad n+b+1 < 2^(m+Regime.pad n+b+1) := Nat.lt_two_pow_self
  refine (Nat.mul_lt_mul_of_pos_left ht (by positivity : 0 < 2^(m+5*Regime.pad n+4))).trans_le ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := pad_le n
  omega

/-- Bound on the entire tape of one forest, including all side and group bits. -/
def forestBits (p n W b m : ℕ) : ℕ :=
  rowCap n b m * (markBits p n W (8*n+b+5) + Regime.pad n)

theorem forestBits_mono (h : r ≤ m) : forestBits p n W b r ≤ forestBits p n W b m :=
  Nat.mul_le_mul_right _ (rowCap_mono h)

/-- These are unconditional properties of the returned list. -/
structure TableBounds (n b U : ℕ) (xs : List (Vec m)) : Prop where
  length : xs.length ≤ rowCap n b m
  nodup : xs.Nodup
  fits : ∀ y ∈ xs, ForestBound.Fits U y

variable {xs : List (Vec m)}

theorem TableBounds.mono (h : TableBounds n b U xs) (le : U ≤ V) : TableBounds n b V xs :=
  ⟨h.length, h.nodup, fun y hy =>
    ForestBound.fits_iff_size.mpr fun j => ((h.fits y hy).size j).trans le⟩

theorem TableBounds.row (h : TableBounds n b U xs) (i : Fin xs.length) :
    ∀ j, (TableRows.row xs i j).natAbs.size ≤ U :=
  (h.fits _ (List.get_mem xs i)).size

/-- Number of non-root levels in the exact emitted forest. -/
def depth (n i : ℕ) : ℕ := 24 * Regime.logarithm n * i - 1

section Emission

variable (n b : ℕ) (A : Spec.Basis p m) (t : Fin p → ℚ) (v target : ℚ)
    (child : List (Vec (m-(Projector.step A v n).cut.val)))

/-- The actual zero-shear reader. Its reservation depends on the observed list. -/
def mark : AuxReader.Mark m :=
  let z := Projector.step A v n
  AuxReader.erase p m A z.cut.val (Nat.le_of_lt_succ z.cut.isLt)
    t v n z.index (depth n z.index + 1) child

/-- The complete request made by `RecPlan.emit`. -/
def request : ℕ :=
  TableRows.tapeBits m (depth n (Projector.step A v n).index) (Regime.pad n)
    (mark n A t v child).bits (Cover.repetitions m (Regime.pad n) b)

/-- The deterministic continuation of the request, on its own bit string. -/
def onTape : Front.Bits (request n b A t v child) → List (Vec m) :=
  TableRows.buildAt A t target n (depth n (Projector.step A v n).index) (Regime.pad n) b
    (mark n A t v child).sample

theorem emit_eq {M : Type → Type} [Monad M] (bits : RecPlan.SupplyBits M) :
    RecPlan.emit bits A t v target n b child =
      onTape n b A t v target child <$> bits (request n b A t v child) := rfl

theorem emit_support (ys : List (Vec m)) :
    ys ∈ (RecPlan.emit RecPlan.fair A t v target n b child).support ↔
      ∃ x, onTape n b A t v target child x = ys := by
  rw [emit_eq, PMF.monad_map_eq_map, PMF.mem_support_map_iff]
  exact ⟨fun ⟨x, _, he⟩ => ⟨x, he⟩, fun ⟨x, he⟩ => ⟨x, TableRows.uniform_mem x, he⟩⟩

/-- This equality counts reserved bits even if the forest stops early. -/
theorem request_eq :
    let J := depth n (Projector.step A v n).index + 1
    request n b A t v child = rowCap n b m * ((mark n A t v child).bits + J * (2*J+1)) := by
  intro J
  rw [request, TableRows.tapeBits_eq, rowCap, Nat.pow_eq, Nat.mul_assoc]

end Emission

/-- Width on every mark tape. The child may contain repetitions, and the
empty child has its own zero-bit implementation. -/
theorem mark_bounds (ok : Regime.Valid c n) (h : ChainInput n W A t)
    (red : Projector.Reduced A) (hv : 0 < v) (fit : Spine.Fits (varianceAt p n W a) v)
    (ha : a ≤ n) (child : List (Vec (m-(Projector.step A v n).cut.val)))
    (hc : ∀ y ∈ child, ForestBound.Fits (r * increment p n W) y) :
    let reader := mark n A t v child
    reader.bits ≤ markBits p n W (ScalarBounds.bits child.length) ∧
      ∀ x, ForestBound.Fits ((r+1) * increment p n W) (reader.sample x) := by
  have ready : Projector.Ready A n := ⟨h.independent, red, h.cols⟩
  let z := Projector.step A v n
  exact erase_bounds p m n W A z.cut.val (Nat.le_of_lt_succ z.cut.isLt) t v z.index
    (depth n z.index + 1) r child h ((by decide : 1 ≤ 4).trans ok.rank) hv
    (window_fit ok ready hv fit ha) ((level_le ok ready hv).trans (depth_le ok)) hc

/-- The complete forest on any tape. No assumption on the scoring threshold
is required. The same bound holds before scoring and deduplication. -/
theorem forest_bounds (ok : Regime.Valid c n) (h : ChainInput n W A t)
    (red : Projector.Reduced A) (hv : 0 < v) (fit : Spine.Fits (varianceAt p n W a) v)
    (ha : a ≤ n) (target : ℚ) (child : List (Vec (m-(Projector.step A v n).cut.val)))
    (hlen : child.length ≤ rowCap n b (m-(Projector.step A v n).cut.val))
    (hc : ∀ y ∈ child, ForestBound.Fits (r * increment p n W) y) :
    let j := depth n (Projector.step A v n).index
    let w := Regime.pad n
    let reader := mark n A t v child
    let R := Cover.repetitions m w b
    let U := (r+1) * increment p n W
    request n b A t v child ≤ forestBits p n W b m ∧
      ∀ x : Front.Bits (request n b A t v child),
        (∀ y ∈ TableRows.raw (TableRows.standardOrder m) j w R reader.sample x,
          ForestBound.Fits U y) ∧
        TableBounds n b U (onTape n b A t v target child x) := by
  intro j w reader R U
  obtain ⟨hb, hs⟩ := mark_bounds ok h red hv fit ha child hc
  constructor
  · have hbits := hb.trans (markBits_mono (length_bits ((Nat.sub_le ..).trans h.cols) hlen))
    have ready : Projector.Ready A n := ⟨h.independent, red, h.cols⟩
    have hj : j+1 ≤ maxDepth n := level_le ok ready hv
    have hd : (j+1)*(2*(j+1)+1) ≤ w := by
      rw [Nat.mul_comm]
      exact (Nat.le_add_right _ 4).trans ((Depth.depth_bits_mono hj).trans
        (ok.bits.trans_eq (Regime.pad_eq n).symm))
    rw [request_eq]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add hbits hd)
  · intro x
    exact ⟨ForestBound.raw _ j w R hs x,
      TableRows.rows_length A t target n _ j w R reader.sample x,
      TableRows.rows_nodup A t target n _ j w R reader.sample x,
      ForestBound.buildAt A t target n j w b hs x⟩

end CVPRelease.RecursiveWidth
