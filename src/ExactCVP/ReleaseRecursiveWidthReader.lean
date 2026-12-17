import ExactCVP.ReleaseRecursiveWidthBudget

/-!
# Width on the actual integer-series tape

The first segment selects a suffix index. Its fallback is an index in the
same list. The second segment has the length computed on the blank key.
Its centers depend on the selected suffix and the actual reverse history.
-/

namespace CVPRelease.RecursiveWidth

open CVP CVP.BinaryFiber CVP.IntegerAveraging RationalChart LevelBits

variable {p n W d m k i J r a : ℕ} {v : ℚ} {t : Fin p → ℚ}

/-- A full mark, including all categorical attempts and all reverse chunks.
Here `a` bounds the bit count of the child list length. -/
def markBits (p n W a : ℕ) : ℕ :=
  let s := Nat.pow n 3
  (s+2)*(2*a+s+3) + n * ScalarBounds.tapeBound (fieldCap p n W) s

theorem markBits_mono {a' : ℕ} (ha : a ≤ a') :
    markBits p n W a ≤ markBits p n W a' := by
  simp only [markBits]
  gcongr

section Binary

variable {A : Spec.Basis p (15*d+m)} {Q : ℚ}

/-- Pointwise certificate on the very tape passed to the integer reader.
Only the selected suffix needs a bound. This includes categorical fallback
and arbitrary scalar timeouts. -/
theorem selected_draw {N : ℕ} (h : ChainInput n W A t) (hn : 1 ≤ n)
    (hQ : 0 < Q) (hV : Spine.Fits (varianceCap p n W) Q) (hJ : J ≤ n)
    (hk : k ≤ 15*d+m) (rows : Fin N → Vec (15*d+m-k)) (fallback : Fin N)
    (a r : ℕ) (M : Maps (15*d) m) :
    let I := RationalReader.input A hk t rows fallback J Q
    let w := RationalReader.width A hk J Q
    let s := Nat.pow n 3
    let tab := IntegerTable.build I.score I.nonempty I.variance (a+s+3)
    let front := Suffix.tapeBits tab (s+2)
    let back := IntegerReverse.tapeBits k w s
    let reader := SeriesReader.reader I n a w J
    ∀ x : Front.Bits reader.count,
      let idx := Suffix.drawIndex tab fallback (r := s+2) (Scalar.front front back x)
      let y := rows idx
      let q := levelWidthSq A M J hk Q
      let c := levelCenter A M J hk t y
      let z := IntegerReverse.program w s q c (Scalar.back front back x)
      let U := (r+1) * increment p n W
      ForestBound.Fits (r * increment p n W) y →
        reader.read M x = Shear.applyT M J (ChartBasis.concat (15*d+m) z y) ∧
        w ≤ fieldCap p n W ∧
        (∀ l, (z l).natAbs.size ≤ U) ∧
        (∀ l, ScalarBounds.ratBits (c l (Reverse.before l z)) ≤ U) ∧
        ForestBound.Fits U (reader.read M x) := by
  intro I w s tab front back reader x idx y q c z U hy
  have hs : 1 ≤ s := Nat.pow_pos hn
  have hsuf : ∀ j, (y j).natAbs.size ≤ 0 + r * increment p n W := by
    rw [Nat.zero_add]
    exact hy.size
  have cert := h.step (Y := 0) (i := r) (S := s) hQ hV M hJ hk hs le_rfl y hsuf
  have draw := (cert.2.2 (Scalar.back front back x)).1
  simp only [Nat.zero_add] at draw
  exact ⟨rfl, cert.2.1, draw.1, draw.2.1, ForestBound.fits_iff_size.mpr draw.2.2⟩

/-- Simultaneous reservation and output bounds, allowing any shear,
any observed list, duplicates and the empty-list branch. -/
theorem prepare_bounds (h : ChainInput n W A t) (hn : 1 ≤ n)
    (hv : 0 < v) (hV : Spine.Fits (varianceCap p n W) (Pick.qSq v n i))
    (hJ : J ≤ n) (hk : k ≤ 15*d+m) (xs : List (Vec (15*d+m-k)))
    (hx : ∀ y ∈ xs, ForestBound.Fits (r * increment p n W) y) :
    let reader := SeriesRows.prepare A hk t v n i J xs
    reader.count ≤ markBits p n W (ScalarBounds.bits xs.length) ∧
      ∀ M x, ForestBound.Fits ((r+1) * increment p n W) (reader.read M x) := by
  constructor
  · have hw : RationalReader.width A hk J (Pick.qSq v n i) ≤ fieldCap p n W :=
      (width_le h.independent h.projections.inputs.1 hV J hk).trans
        (H_mono le_rfl h.cols le_rfl le_rfl hJ)
    refine (SeriesRows.count A hk t v n i J xs hv).trans ?_
    exact Nat.add_le_add_left (Nat.mul_le_mul (hk.trans h.cols)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right hw _) _))) _
  · unfold SeriesRows.prepare
    by_cases pos : 0 < xs.length
    · rw [dite_eq_left pos]
      intro M x
      have cert := selected_draw h hn (window_pos hv n i) hV hJ hk xs.get ⟨0,pos⟩
        (ScalarBounds.bits xs.length) r M x
      exact (cert (hx _ (List.get_mem xs _))).2.2.2.2
    · rw [dite_eq_right pos]
      intro _ _ _
      exact Nat.pow_pos (by decide : 0 < 2)

end Binary

/-- Quantify the contract over the column count before erasing the
zero-dimensional left block. The same cast transports both tape and row. -/
def ReaderBounds (n W : ℕ) (f : AuxReader.Factory p m) : Prop :=
  ∀ (A : Spec.Basis p m) (k : ℕ) (hk : k ≤ m) (t : Fin p → ℚ) (v : ℚ) (i J r : ℕ)
    (xs : List (Vec (m-k))), ChainInput n W A t → 1 ≤ n → 0 < v →
    Spine.Fits (varianceCap p n W) (Pick.qSq v n i) → J ≤ n →
    (∀ y ∈ xs, ForestBound.Fits (r * increment p n W) y) →
    let reader := f A k hk t v n i J xs
    reader.bits ≤ markBits p n W (ScalarBounds.bits xs.length) ∧
      ∀ x, ForestBound.Fits ((r+1) * increment p n W) (reader.sample x)

theorem raw_bounds (p m n W : ℕ) : ReaderBounds n W (AuxReader.raw p m) := by
  intro A k hk t v i J r xs h hn hv hV hJ hx
  have cert := prepare_bounds h hn hv hV hJ hk xs hx
  exact ⟨cert.1, cert.2 (RationalReader.blanks 0 m)⟩

theorem erase_bounds (p m n W : ℕ) : ReaderBounds n W (AuxReader.erase p m) := by
  have transport {l l' : ℕ} (e : l = l') {f : AuxReader.Factory p l}
      (h : ReaderBounds n W f) :
      ReaderBounds n W (Eq.mp (congrArg (AuxReader.Factory p) e) f) := by
    subst l'
    exact h
  exact transport (Nat.zero_add m) (raw_bounds p m n W)

end CVPRelease.RecursiveWidth
