import ExactCVP.ReleaseShortestRAMWriter

/-! Caller handoff. Only the decoded portion of the coefficient table is input.
All widths are measured on the original data, even on rows that will lose. -/

namespace CVPRelease.ShortestRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)
open ScoreRAM

open SVPBoost (Reply Tape)

variable {m n p q a out k w : ℕ} {s y : LinftySVP.Algorithm.Memory} {W : Window}
  {X : IntTable m n} {xs : Tape n}

/-- Exact promise of the external decoder, in call order. A rejection costs
a whole row and must actually be stored as zeros. -/
def PreparedRows (a : ℕ) (xs : Tape n) (s : LinftySVP.Algorithm.Memory) : Prop :=
  ∀ i : Fin xs.length, RowAt s (a+n*n+i.val*n) ((xs.get i).getD 0)

theorem prepared_iff :
    PreparedRows a xs s ↔ ∀ i (h : i < xs.length) (j : Fin n),
      s (a+n*n+i*n+j.val) = (xs[i].getD 0) j := by
  constructor
  · exact fun h i hi j => h ⟨i,hi⟩ j
  · exact fun h i => h i.val i.isLt

/-- An incremental batch can establish the handoff on every iteration. -/
theorem prepared_snoc (r : Reply n) :
    PreparedRows a (xs ++ [r]) s ↔
      PreparedRows a xs s ∧ RowAt s (a+n*n+xs.length*n) (r.getD 0) := by
  rw [prepared_iff, prepared_iff]
  constructor
  · intro h
    constructor
    · intro i hi j
      have atI := h i (by simp; omega) j
      rw [List.getElem_append_left hi] at atI
      exact atI
    · intro j
      simpa using h xs.length (by simp) j
  · rintro ⟨h, last⟩ i hi j
    by_cases lt : i < xs.length
    · rw [List.getElem_append_left lt]
      exact h i lt j
    · have eq : i = xs.length := by simp at hi; omega
      subst i
      simpa using last j

/-- The score destination avoids every input. Only the first square of the
coefficient region is written, so read-only data may alias consistently. -/
structure Buffers (W : Window) (p q a out m n k : ℕ) : Prop extends
    TableLayout W p q a out m n (n+k) where
  matrix : Disjoint (rg p (m*n)) (rg a (n*n))
  target : Disjoint (rg q m) (rg a (n*n))

/-- Register 126 holds k. Register 215 and all workspace are unconstrained. -/
structure Input (p q a out : ℕ) (X : IntTable m n) (xs : Tape n) (s : LinftySVP.Algorithm.Memory) : Prop where
  args : Args p q a m n s
  dest : s 216 = (out : ℤ)
  count : s 126 = (xs.length : ℤ)
  matrix : TableAt s p X
  target : RowAt s q (0 : Fin m → ℤ)
  replies : PreparedRows a xs s

theorem Input.after_units (h : Input p q a out X xs s)
    (buf : Buffers W p q a out m n xs.length) (fr : SameOutside (unitsWrites a n) s y)
    (units : TableAt y a (SVPBoost.unit (n := n))) (count : y 215 = ((n+xs.length : ℕ) : ℤ)) :
    TableInput p q a out X 0 (rows xs) y := by
  have := buf.zHigh
  have keep (r : ℕ) (lo : 210 ≤ r) (hi : r ≤ 216) (ne : r ≠ 215) : y r = s r :=
    fr r (by rw [mem_unitsWrites]; omega)
  have data {b d : ℕ} (high : 258 ≤ b) (dis : Disjoint (rg b d) (rg a (n*n)))
      (i : Fin d) : y (b+i.val) = s (b+i.val) := by
    have mem : b+i.val ∈ rg b d := mem_rg.mpr ⟨by omega, by omega⟩
    have free := Finset.disjoint_left.mp dis mem
    rw [mem_rg] at free
    exact fr _ (by rw [mem_unitsWrites]; omega)
  refine ⟨⟨⟨(keep 210 (by decide) (by decide) (by decide)).trans h.args.rows,
    (keep 211 (by decide) (by decide) (by decide)).trans h.args.cols,
    (keep 212 (by decide) (by decide) (by decide)).trans h.args.matrix,
    (keep 213 (by decide) (by decide) (by decide)).trans h.args.target,
    (keep 214 (by decide) (by decide) (by decide)).trans h.args.coeff⟩, count,
    (keep 216 (by decide) (by decide) (by decide)).trans h.dest⟩, ?_, ?_, ?_⟩
  · apply Edge.tableAt_iff_flat.mpr
    exact fun i => (data buf.xHigh buf.matrix i).trans (Edge.tableAt_iff_flat.mp h.matrix i)
  · exact fun i => (data buf.vHigh buf.target i).trans (h.target i)
  · intro i
    cases i using Fin.addCases with
    | left i =>
      rw [rows_unit]
      exact units i
    | right i =>
      rw [rows_reply, Fin.val_natAdd, Nat.add_mul, ← Nat.add_assoc]
      intro j
      exact (fr _ (by rw [mem_unitsWrites]; omega)).trans (h.replies i j)

theorem prepare_exact (h : Input p q a out X xs s) (buf : Buffers W p q a out m n xs.length) :
    ∃ y, Traced W unitsText s y (unitsTicks n) (unitsWrites a n) (unitsLog a n) ∧
      TableInput p q a out X 0 (rows xs) y := by
  have cap := buf.zEnd
  rw [Nat.add_mul] at cap
  have := buf.outEnd
  obtain ⟨y, path, units, count⟩ := units_exact buf.zHigh (W := W) (by omega) (by omega)
    h.args.coeff h.args.cols h.count
  exact ⟨y,path,h.after_units buf path.frame units count⟩

/-- Maximum bit count on the indicated consecutive input words. -/
def widthAt (s : LinftySVP.Algorithm.Memory) (b d : ℕ) : ℕ :=
  (Finset.range d).sup fun j => LinftySVP.Algorithm.bits (s (b+j))

def measured (s : LinftySVP.Algorithm.Memory) (p q a m n k : ℕ) : ℕ :=
  max 1 (max (widthAt s p (m*n)) (max (widthAt s q m) (widthAt s (a+n*n) (k*n))))

theorem widthAt_le {b d : ℕ} :
    widthAt s b d ≤ w ↔ Edge.RegionFits s b d w := by
  simp only [widthAt, Finset.sup_le_iff, Finset.mem_range, Edge.RegionFits]

theorem measured_le :
    measured s p q a m n k ≤ w ↔
      1 ≤ w ∧ Edge.RegionFits s p (m*n) w ∧ Edge.RegionFits s q m w ∧
        Edge.RegionFits s (a+n*n) (k*n) w := by
  simp only [measured, max_le_iff, widthAt_le]

theorem Input.fits (h : Input p q a out X xs s) (hw : measured s p q a m n xs.length ≤ w) :
    FitsTable w X ∧ Fits w (0 : Fin m → ℤ) ∧ FitsTable w (rows xs) := by
  obtain ⟨one, hx, hv, hz⟩ := measured_le.mp hw
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [← h.matrix i j]
    exact hx.rows i j
  · intro i
    rw [← h.target i]
    exact hv i.val i.isLt
  · intro i j
    cases i using Fin.addCases with
    | left i =>
      rw [rows_unit, SVPBoost.unit]
      split
      · exact one
      · exact Nat.zero_le _
    | right i =>
      rw [rows_reply, ← h.replies i j]
      exact hz.rows i j

#print axioms prepared_snoc
#print axioms prepare_exact
#print axioms measured_le
#print axioms Input.fits

end CVPRelease.ShortestRAM
