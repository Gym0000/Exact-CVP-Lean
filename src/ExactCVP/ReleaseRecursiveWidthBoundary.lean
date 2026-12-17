import ExactCVP.ReleaseRecursiveWidthBuild

/-!
# Boundary paths

These tests concern the actual recursion, its particular empty-list
reader and the original bit-dependent table constructor. The empty atom
is characterized without assuming a successful construction or even a
valid rank.
-/

namespace CVPRelease.RecursiveWidth

open CVP.IntegerAveraging RationalChart RecPlan

variable {p m n b k i J : ℕ} {A : Spec.Basis p m} {t : Fin p → ℚ} {v : ℚ}

/-- The full-cut branch uses no tapes and returns a singleton. -/
theorem full_cut (h : (Projector.step A v n).cut.val = m) (b : ℕ) (t : Fin p → ℚ) :
    build fair n b A t v = PMF.pure [fun _ => 0] := by
  rw [build, grow, (Projector.step_none_iff A v n).mpr h]
  rfl

/-- Zero columns require no lower bound on the rank, variance or fuel budget. -/
theorem zero_columns (A : Spec.Basis p 0) (t : Fin p → ℚ) (v : ℚ) (n b : ℕ) :
    build fair n b A t v = PMF.pure [fun _ => 0] :=
  full_cut (Projector.step_empty A v n).1 b t

theorem exhausted (A : Spec.Basis p m) (t : Fin p → ℚ) (v : ℚ) (n b : ℕ) :
    grow fair n b 0 A t v = PMF.pure [] := by rw [grow]; rfl

/-- A concrete one-sided final tape works for every possible child. -/
theorem false_tape (A : Spec.Basis p m) (t : Fin p → ℚ) (v target : ℚ) (n b : ℕ)
    (child : List (Vec (m-(Projector.step A v n).cut.val))) :
    onTape n b A t v target child (fun _ => false) = [] :=
  TableRows.rows_false ..

/-- Every nonterminal public call really can return the empty table. -/
theorem empty_mem_support_iff :
    [] ∈ (build fair n b A t v).support ↔ (Projector.step A v n).cut.val < m := by
  constructor
  · intro h
    refine lt_of_le_of_ne (Nat.le_of_lt_succ (Projector.step A v n).cut.isLt) ?_
    intro full
    rw [full_cut full] at h
    rw [PMF.mem_support_pure_iff] at h
    contradiction
  · intro proper
    rw [build, grow]
    cases move : (Projector.step A v n).variance with
    | none => exact (proper.ne ((Projector.step_none_iff A v n).mp move)).elim
    | some u =>
      let z := Projector.step A v n
      obtain ⟨child, hc⟩ := (grow fair n b m (Projector.image A z.cut.val)
        (projectOff A z.cut.val t) u).support_nonempty
      exact (PMF.mem_support_bind_iff ..).mpr
        ⟨child, hc, (emit_support ..).mpr ⟨_, false_tape ..⟩⟩

/-- The zero-dimensional cast in the auxiliary reader preserves the
exact zero-bit, zero-mark behavior of the empty branch. -/
theorem erase_empty (A : Spec.Basis p m) (hk : k ≤ m) (t : Fin p → ℚ) (v : ℚ) (n i J : ℕ) :
    let reader := AuxReader.erase p m A k hk t v n i J []
    reader.bits = 0 ∧ ∀ x, reader.sample x = 0 := by
  let P := fun {l : ℕ} (f : AuxReader.Factory p l) =>
    ∀ (B : Spec.Basis p l) (j : ℕ) (hj : j ≤ l),
      let reader := f B j hj t v n i J []
      reader.bits = 0 ∧ ∀ x, reader.sample x = 0
  have transport {l l' : ℕ} (e : l = l') {f : AuxReader.Factory p l} (h : P f) :
      P (Eq.mp (congrArg (AuxReader.Factory p) e) f) := by
    subst l'
    exact h
  have raw : P (AuxReader.raw p m) := fun _ _ _ => ⟨rfl, fun _ => rfl⟩
  exact transport (Nat.zero_add m) raw A k hk

/-- Even with no child the full routing tape is reserved. Every returned
row is zero, whether there was a match or no match. -/
theorem empty_child (A : Spec.Basis p m) (t : Fin p → ℚ) (v target : ℚ) (n b : ℕ) :
    let J := depth n (Projector.step A v n).index + 1
    request n b A t v [] = rowCap n b m * (J * (2*J+1)) ∧
      ∀ x, ∀ y ∈ onTape n b A t v target [] x, y = 0 := by
  intro J
  let z := Projector.step A v n
  have empty := erase_empty A (Nat.le_of_lt_succ z.cut.isLt) t v n z.index J
  have hb : (mark n A t v []).bits = 0 := empty.1
  have hz : ∀ x, (mark n A t v []).sample x = 0 := empty.2
  constructor
  · rw [request_eq, hb, Nat.zero_add]
  · have hs : ∀ x, ForestBound.Fits 0 ((mark n A t v []).sample x) := by
      intro x
      rw [hz]
      exact fun _ => Nat.zero_lt_one
    intro x y hy
    have h := ForestBound.buildAt A t target n (depth n z.index) (Regime.pad n) b hs x y hy
    funext j
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (h j)))

/-- An empty prefix and two equal rows force the same output for every
categorical choice, including fallback. This tests duplicate negative
suffixes just as it does duplicate zero suffixes. -/
theorem repeated_suffix (A : Spec.Basis p (15*0+m)) (t : Fin p → ℚ) (v : ℚ)
    (n i J : ℕ) (y : Vec (15*0+m)) :
    let reader := SeriesRows.prepare A (Nat.zero_le _) t v n i J [y,y]
    ∀ M x, reader.read M x = y := by
  intro reader M x
  have eq (j : Fin [y,y].length) : [y,y].get j = y := by
    fin_cases j <;> rfl
  have out (j : Fin [y,y].length) (z : Reverse.State 0) :
      ShearedLeaf.reconstruct M J [y,y].get j z = y := by
    rw [ShearedLeaf.reconstruct, eq, Shear.applyT_eq, Shear.T_aux, Matrix.one_mulVec]
    funext l
    exact ChartBasis.concat_of_le (n := 15*0+m) z y l (Nat.zero_le _)
  have selected {d l k N : ℕ} (I : Supply.Input d l k N) (a w : ℕ)
      (M : CVP.BinaryFiber.Maps (15*d) l) (bits : Front.Bits (SeriesReader.reader I n a w J).count) :
      ∃ j z, (SeriesReader.reader I n a w J).read M bits =
        ShearedLeaf.reconstruct M J I.suffix j z := by
    let s := Nat.pow n 3
    let tab := IntegerTable.build I.score I.nonempty I.variance (a+s+3)
    let u := Suffix.tapeBits tab (s+2)
    let w' := IntegerReverse.tapeBits k w s
    let j := Suffix.drawIndex tab I.fallback (r := s+2) (Scalar.front u w' bits)
    exact ⟨j, IntegerReverse.program w s (I.widths M) (I.center M j)
      (Scalar.back u w' bits), rfl⟩
  let hk := Nat.zero_le (15*0+m)
  let Q := Pick.qSq v n i
  let I := RationalReader.input A hk t [y,y].get ⟨0, Nat.zero_lt_succ _⟩ J Q
  obtain ⟨j,z,he⟩ := selected I (ScalarBounds.bits [y,y].length)
    (RationalReader.width A hk J Q) M x
  exact he.trans (out j z)

/-- With a singleton child the total weight is exactly one full numerator.
The categorical segment therefore has a known length for every score. -/
theorem singleton_bits {d : ℕ} (A : Spec.Basis p (15*d+m)) (hk : k ≤ 15*d+m)
    (t : Fin p → ℚ) (hv : 0 < v) (n i J : ℕ) (y : Vec (15*d+m-k)) :
    let w := RationalReader.width A hk J (Pick.qSq v n i)
    (SeriesRows.prepare A hk t v n i J [y]).count =
      (n^3+2) * (1+n^3+3) + IntegerReverse.tapeBits k w (n^3) := by
  intro w
  have count (I : Supply.Input d m k 1) (hQ : 0 < I.variance) :
      (SeriesReader.reader I n 1 w J).count =
        (n^3+2) * (1+n^3+3) + IntegerReverse.tapeBits k w (n^3) := by
    let s := Nat.pow n 3
    have h := IntegerTable.tapeBits_bounds I.score I.nonempty I.variance (1+s+3)
      hQ (a := 0) (by decide) (s+2)
    rw [Nat.zero_add] at h
    dsimp only [SeriesReader.reader, IntegerTable.bits]
    exact congrArg (· + IntegerReverse.tapeBits k w s) (Nat.le_antisymm h.2 h.1)
  rw [SeriesRows.prepare, dite_eq_left (show 0 < [y].length from Nat.zero_lt_succ _)]
  dsimp only
  rw [show ScalarBounds.bits [y].length = 1 from rfl]
  exact count _ (window_pos hv n i)

/-- At rank one and variance one, length 512 is on the closed boundary.
Increasing the length by one produces a zero cut, then a full successor
cut at the computed next variance. These small ranks test the code
independently of the large-rank acceptance test. -/
theorem adjacent_cuts :
    let A : Spec.Basis 1 1 := fun _ _ => Exact.integer 512
    let B : Spec.Basis 1 1 := fun _ _ => Exact.integer 513
    let z := Projector.step B 1 1
    let u := Exact.integer 268435456
    (Projector.step A 1 1).cut.val = 1 ∧ (Projector.step A 1 1).variance = none ∧
      z.cut.val = 0 ∧ z.variance = some u ∧
      (Projector.step (Projector.image B z.cut.val) u 1).variance = none := by
  decide +kernel

/-- The proper-cut example above uses a real singleton child. Its mark
reserves 15 categorical bits and a 53-bit width for the reverse chunk.
The one-sided forest still reserves all 3072 records and returns no rows. -/
theorem failed_path :
    let A : Spec.Basis 1 1 := fun _ _ => Exact.integer 513
    let t : Fin 1 → ℚ := fun _ => Exact.zero
    [] ∈ (build fair 1 0 A t 1).support ∧
      ∃ ts, Path 1 0 2 A t 1 [] ts ∧ ts.length = 1 ∧ bitCount ts = 3770413394973696 := by
  intro A t
  let z := Projector.step A 1 1
  let B := Projector.image A z.cut.val
  let y := projectOff A z.cut.val t
  let u := Exact.integer 268435456
  let child : List (Vec (1-z.cut.val-(Projector.step B u 1).cut.val)) := [fun _ => 0]
  have tail : Path 1 0 1 B y u child [] := .terminal adjacent_cuts.2.2.2.2
  have move : z.variance = some u := adjacent_cuts.2.2.2.1
  have path := Path.more (t := t) move tail (fun _ => false)
  rw [false_tape] at path
  refine ⟨path.support, _, path, rfl, ?_⟩
  rw [bitCount_append]
  change 0 + request 1 0 B y u child = _
  rw [Nat.zero_add]
  dsimp only [child, B, y]
  rw [show z.cut.val = 0 from adjacent_cuts.2.2.1, Projector.image_zero, Projector.projectOff_zero]
  let j := (Projector.step A u 1).index
  let hk := Nat.le_of_lt_succ (Projector.step A u 1).cut.isLt
  have w : RationalReader.width (d := 0) (m := 1) A hk (depth 1 j + 1)
      (Pick.qSq u 1 j) = 53 := by
        dsimp only [hk, j, A, u]
        decide +kernel
  have bits : (mark 1 A t u [fun _ => 0]).bits = 1227348109167 := by
    have h := singleton_bits (d := 0) (m := 1) A hk t (show 0 < u by unfold u; decide +kernel)
      1 j (depth 1 j + 1) (fun _ => 0)
    dsimp only at h
    rw [w] at h
    exact h.trans (by dsimp only [A, u]; decide +kernel)
  rw [request_eq, bits]
  dsimp only [A, u]
  decide +kernel

end CVPRelease.RecursiveWidth
