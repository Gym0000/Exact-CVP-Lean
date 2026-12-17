import ExactCVP.ReleaseForestCostCaps

/-!
# The exact reservation of an auxiliary mark

The erased zero-row shear has identity matrix. This lets us use the
ordinary chart scan for any number of columns, without a cast on the
caller or its table. The ticket width depends on the realized scores.
-/

namespace CVPRelease.ForestCost

open CVP CVP.IntegerAveraging RationalChart

variable {p m k n b H : ℕ}

theorem blank_matrix (A : Spec.Basis p (15*0+m)) (J : ℕ) :
    levelMatrix A (RationalReader.blanks 0 m) J = A := by
  let M := RationalReader.blanks 0 m
  have ht : Shear.T M J = 1 := by
    ext i j
    cases i using Fin.addCases with
    | left i => exact Fin.elim0 i
    | right i =>
      cases j using Fin.addCases with
      | left j => exact Fin.elim0 j
      | right j =>
        simp only [Shear.T_right_right, Matrix.one_apply, Fin.natAdd_inj, eq_comm (a := j)]
  rw [levelMatrix_eq, show Shear.T (RationalReader.blanks 0 m) J = 1 from ht,
    map_one, Matrix.mul_one]

/-- The exact scan in the nonempty branch of SeriesRows.prepare. -/
theorem blank_width (A : Spec.Basis p (15*0+m)) (hk : k ≤ 15*0+m) (J : ℕ) (Q : ℚ) :
    RationalReader.width A hk J Q = widthBits A hk Q := by
  rw [LevelBits.width_eq A (RationalReader.blanks 0 m) J, blank_matrix]

theorem blank_width_iff (A : Spec.Basis p (15*0+m)) (hk : k ≤ 15*0+m) (J : ℕ) (Q : ℚ) :
    widthBits A hk Q ≤ H ↔
      ∀ i, ScalarBounds.ratBits (levelWidthSq A (RationalReader.blanks 0 m) J hk Q i) ≤ H := by
  rw [← blank_width A hk J, RationalReader.width, LevelBits.maximum_le_iff]

/-- The indexed score input to the shared integer table. -/
def scores (A : Spec.Basis p m) (k : ℕ) (t : Fin p → ℚ)
    (xs : List (Vec (m-k))) (i : Fin xs.length) : ℚ :=
  let x := suffixShift A k t (xs.get i)
  Exact.dot x x

/-- Precision of every numerator, determined before drawing any marks. -/
def precision (n L : ℕ) := ScalarBounds.bits L + Nat.pow n 3 + 3

def weights (A : Spec.Basis p m) (k : ℕ) (t : Fin p → ℚ) (Q : ℚ) (n : ℕ)
    (xs : List (Vec (m-k))) (pos : 0 < xs.length) : Suffix.Table xs.length :=
  IntegerTable.build (scores A k t xs) pos Q (precision n xs.length)

/-- One ticket, with the actual sum of the stored weights. -/
def ticket (A : Spec.Basis p m) (k : ℕ) (t : Fin p → ℚ) (Q : ℚ) (n : ℕ)
    (xs : List (Vec (m-k))) : ℕ :=
  if pos : 0 < xs.length then Nat.clog 2 (Suffix.total (weights A k t Q n xs pos)) else 0

/-- A zero-length capture skips both the table and the reverse sampler. -/
def mark (n k L ticketWidth scalarWidth : ℕ) : ℕ :=
  if 0 < L then (Nat.pow n 3 + 2) * ticketWidth +
    k * ScalarBounds.tapeBound scalarWidth (Nat.pow n 3)
  else 0

/-- Transport both branches through the rank erasure in AuxReader. -/
def ReaderExact (F : AuxReader.Factory p m) : Prop :=
  ∀ (A : Spec.Basis p m) (k : ℕ) (hk : k ≤ m) (t : Fin p → ℚ) (v : ℚ) (n i J : ℕ)
    (xs : List (Vec (m-k))),
    let Q := Pick.qSq v n i
    (F A k hk t v n i J xs).bits =
      mark n k xs.length (ticket A k t Q n xs) (widthBits A hk Q)

theorem raw_exact (p m : ℕ) : ReaderExact (AuxReader.raw p m) := by
  intro A k hk t v n i J xs Q
  change (SeriesRows.prepare A hk t v n i J xs).count = _
  unfold SeriesRows.prepare mark ticket
  by_cases pos : 0 < xs.length
  · rw [dite_eq_left pos, ite_eq_left pos, dite_eq_left pos, ← blank_width A hk J Q]
    rfl
  · rw [dite_eq_right pos, ite_eq_right pos]

theorem erase_exact (p m : ℕ) : ReaderExact (AuxReader.erase p m) := by
  have castExact {r s : ℕ} (e : r = s) {F : AuxReader.Factory p r} (h : ReaderExact F) :
      ReaderExact (Eq.mp (congrArg (AuxReader.Factory p) e) F) := by
    subst s
    exact h
  exact castExact (Nat.zero_add m) (raw_exact p m)

theorem variance_pos {v : ℚ} (hv : 0 < v) (n i : ℕ) : 0 < Pick.qSq v n i := by
  have hp := Real.sqrt_pos.mpr (Rat.cast_pos.mpr hv : (0:ℝ) < v)
  rw [← Rat.cast_pos (K:=ℝ), Pick.cast_qSq (Real.sq_sqrt (Rat.cast_nonneg.mpr hv.le)).symm]
  exact sq_pos_of_pos (Pick.q_pos hp _ _)

/-- The full ordered array is built once. Its length counts the captured
rows, while the precision and the ticket depend only logarithmically on
that count. This also covers ties and repeated scores. -/
theorem weights_spec (A : Spec.Basis p m) (k : ℕ) (t : Fin p → ℚ) {Q : ℚ} (hq : 0 < Q)
    (n : ℕ) (xs : List (Vec (m-k))) (pos : 0 < xs.length) :
    let a := ScalarBounds.bits xs.length
    let tab := weights A k t Q n xs pos
    (List.ofFn (scores A k t xs)).length = xs.length ∧ tab.toArray.size = xs.length ∧
    Suffix.Resources tab a (n^3) ∧
    precision n xs.length ≤ ticket A k t Q n xs ∧ ticket A k t Q n xs ≤ 2*a + n^3 + 3 := by
  have ha : xs.length ≤ 2 ^ ScalarBounds.bits xs.length := by
    rw [ScalarBounds.bits_eq_size]
    exact (Nat.size_le.mp le_rfl).le
  have res := IntegerTable.build_resources (scores A k t xs) pos Q hq ha (n^3)
  intro a tab
  rw [ticket, dite_eq_left pos]
  exact ⟨List.length_ofFn, tab.size_toArray, res, res.ticket_bits⟩

theorem ticket_le (A : Spec.Basis p m) (k : ℕ) (t : Fin p → ℚ) {Q : ℚ} (hq : 0 < Q)
    (n : ℕ) (xs : List (Vec (m-k))) :
    ticket A k t Q n xs ≤ 2 * ScalarBounds.bits xs.length + n^3 + 3 := by
  by_cases pos : 0 < xs.length
  · exact (weights_spec A k t hq n xs pos).2.2.2.2
  · rw [ticket, dite_eq_right pos]
    exact Nat.zero_le _

theorem mark_le {L T W : ℕ} (ht : T ≤ 2 * ScalarBounds.bits L + n^3 + 3) :
    mark n k L T W ≤ markCap n (ScalarBounds.bits L) k W := by
  unfold mark
  split
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) _
  · exact Nat.zero_le _

theorem scores_size (A : Spec.Basis p m) (k : ℕ) (t : Fin p → ℚ)
    {xs : List (Vec (m-k))} (h : xs.length ≤ rows n b (m-k)) :
    let L := (List.ofFn (scores A k t xs)).length
    L ≤ rows n b (m-k) ∧ L.size ≤ indexCap n b (m-k) ∧
      precision n L ≤ indexCap n b (m-k) + n^3 + 3 := by
  dsimp only
  rw [List.length_ofFn, precision]
  have hb := bits_le h
  exact ⟨h, (ScalarBounds.bits_eq_size _).symm.trans_le hb,
    Nat.add_le_add_right (Nat.add_le_add_right hb _) _⟩

#print axioms scores
#print axioms precision
#print axioms weights
#print axioms ticket
#print axioms mark
#print axioms ReaderExact
#print axioms blank_width_iff
#print axioms erase_exact
#print axioms weights_spec
#print axioms scores_size
#print axioms blank_matrix
#print axioms blank_width
#print axioms raw_exact
#print axioms variance_pos
#print axioms ticket_le
#print axioms mark_le

end CVPRelease.ForestCost
