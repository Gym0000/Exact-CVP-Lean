import ExactCVP.ReleaseTotalWidthStep

/-!
# Unconditional width along every recursive tape path

The descent uses the original projection certificate and a depth-dependent
variance bound. Each return appends one actual request and adds one width
increment. A strict drop between consecutive post-cut ranks pays for all
earlier requests in the same geometric bound.
-/

namespace CVPRelease.TotalWidth

open CVP.IntegerAveraging RationalChart LevelBits RecPlan
open RecursiveWidth (Path PathBounds TableBounds Tape bitCount bitCount_append
  increment varianceAt initial_fit start project depth depth_le mark markBits
  markBits_mono length_bits erase_bounds rowCap rowCap_pos request request_eq
  forestBits forestBits_mono double_forestBits onTape)

variable {p m n W a b f r : ℕ} {c : CVP.Parameters.Schedule}
    {A : Spec.Basis p m} {t : Fin p → ℚ} {v : ℚ}

/-- The route, including its root, fits the dispatcher's padding budget. -/
theorem routing_le (ok : Regime.Valid c n) (A : Spec.Basis p m) (v : ℚ) :
    let J := depth n (Projector.step A v n).index + 1
    J * (2*J+1) ≤ Regime.pad n := by
  intro J
  have hj := level_le A v ((by decide : 0 < 4).trans_le ok.rank)
  rw [Nat.mul_comm]
  exact (Nat.le_add_right _ 4).trans ((Depth.depth_bits_mono hj).trans
    (ok.bits.trans_eq (Regime.pad_eq n).symm))

/-- The auxiliary reader handles arbitrary observed children, including
empty lists and duplicates. The count uses the observed list length. -/
theorem mark_bounds (ok : Regime.Valid c n) (h : ChainInput n W A t)
    (hv : 0 < v) (fit : Spine.Fits (varianceAt p n W a) v) (ha : a ≤ n)
    (child : List (Vec (m-(Projector.step A v n).cut.val)))
    (hc : ∀ y ∈ child, ForestBound.Fits (r * increment p n W) y) :
    let reader := mark n A t v child
    reader.bits ≤ markBits p n W (ScalarBounds.bits child.length) ∧
      ∀ x, ForestBound.Fits ((r+1) * increment p n W) (reader.sample x) := by
  let z := Projector.step A v n
  have hn : 0 < n := (by decide : 0 < 4).trans_le ok.rank
  exact erase_bounds p m n W A z.cut.val (Nat.le_of_lt_succ z.cut.isLt) t v z.index
    (depth n z.index + 1) r child h hn hv (window_fit ok A fit ha)
    ((level_le A v hn).trans (depth_le ok)) hc

/-- Every tape is covered, including observations discarded by the score
test or deduplication. The scoring threshold is unrestricted. -/
theorem forest_bounds (ok : Regime.Valid c n) (h : ChainInput n W A t)
    (hv : 0 < v) (fit : Spine.Fits (varianceAt p n W a) v) (ha : a ≤ n)
    (target : ℚ) (child : List (Vec (m-(Projector.step A v n).cut.val)))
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
  obtain ⟨hb, hs⟩ := mark_bounds ok h hv fit ha child hc
  constructor
  · rw [request_eq]
    have paid := hb.trans (markBits_mono (length_bits ((Nat.sub_le ..).trans h.cols) hlen))
    exact Nat.mul_le_mul_left _ (Nat.add_le_add paid (routing_le ok A v))
  · intro x
    exact ⟨ForestBound.raw _ j w R hs x,
      TableRows.rows_length A t target n _ j w R reader.sample x,
      TableRows.rows_nodup A t target n _ j w R reader.sample x,
      ForestBound.buildAt A t target n j w b hs x⟩

/-- One additional request at a strictly larger rank. The previous total
fits in one copy of the new forest budget, leaving a second copy for x. -/
theorem append_bounds {xs : List (Vec r)} {ts : List Tape} {ys : List (Vec m)}
    (below : PathBounds p n W b xs ts) (drop : r < m) (x : Tape)
    (cost : x.1 ≤ forestBits p n W b m)
    (out : TableBounds n b ((ts.length+1) * increment p n W) ys) :
    PathBounds p n W b ys (ts ++ [x]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_singleton]
    exact Nat.succ_le_of_lt (below.calls.trans_lt drop)
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact (below.each e he).trans (forestBits_mono drop.le)
    · obtain rfl := List.mem_singleton.mp he
      exact cost
  · rw [bitCount_append, two_mul]
    exact Nat.add_le_add (below.total.trans (double_forestBits drop)) cost
  · rw [List.length_append, List.length_singleton]
    exact out

variable {ys : List (Vec (m-(Projector.step A v n).cut.val))} {ts : List Tape}

/-- The initial cut may leave all columns in place. Only later cuts must
pay for the next depth, as expressed by the invariant on a and the rank. -/
theorem path_bounds (ok : Regime.Valid c n) (path : Path n b f A t v ys ts)
    (h : ChainInput n W A t) (hv : 0 < v) (fit : Spine.Fits (varianceAt p n W a) v)
    (cap : a + (m-(Projector.step A v n).cut.val) ≤ n) :
    PathBounds p n W b ys ts := by
  induction path generalizing a with
  | exhausted =>
    exact ⟨Nat.zero_le _, by simp, Nat.zero_le _, Nat.zero_le _, List.nodup_nil, by simp⟩
  | terminal =>
    refine ⟨Nat.zero_le _, by simp, Nat.zero_le _, rowCap_pos .., by simp, ?_⟩
    intro y hy
    obtain rfl := List.mem_singleton.mp hy
    exact fun _ => Nat.pow_pos (by decide : 0 < 2)
  | @more m f A t v u move ts child tail x ih =>
    let z := Projector.step A v n
    let B := Projector.image A z.cut.val
    let y := projectOff A z.cut.val t
    let l := m-z.cut.val-(Projector.step B u n).cut.val
    obtain ⟨proper, hu, _, drop⟩ := progress h.cols hv move
    have cap' : a+1+l ≤ n := by
      change l < m-z.cut.val at drop
      change a + (m-z.cut.val) ≤ n at cap
      omega
    have hB : ChainInput n W B y := project h proper.le
    have fit' := successor_fit ok h fit move
    have below := ih hB hu fit' cap'
    have result := forest_bounds ok hB hu fit' ((Nat.le_add_right ..).trans cap')
      (Pick.qSq v n z.index) child below.table.length below.table.fits
    exact append_bounds below drop ⟨_, x⟩ result.1 (result.2 x).2

/-- Full column rank suffices for every fuel, confidence and tape path
on a rectangular matrix with at most n columns. -/
theorem all_paths (ok : Regime.Valid c n) (hm : m ≤ n)
    (hA : LinearIndependent ℚ A.col) (hv : 0 < v)
    (ha : ∀ i j, Spine.Fits W (A i j)) (ht : ∀ i, Spine.Fits W (t i))
    (hV : Spine.Fits W v) (path : Path n b f A t v ys ts) :
    PathBounds p n W b ys ts := by
  apply path_bounds ok path (start hm hA ha ht) hv (initial_fit p n hV)
  rw [Nat.zero_add]
  exact (Nat.sub_le ..).trans hm

end CVPRelease.TotalWidth
