import ExactCVP.ReleaseTabSelectMath

/-! Physical descriptor, array capacities and sufficient operand widths. -/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)

/-- The parameters kept across both calls. No measured width, distinct
count, minimum or margin product is supplied in this descriptor. -/
structure Extra (B : Buffers) (c : Scalars) (p : ℕ) (s : Memory) : Prop where
  ambient : s 230 = (p : ℤ)
  matrix : s 231 = (B.matrix : ℤ)
  target : s 232 = (B.target : ℤ)
  scores : s 233 = (B.scores : ℤ)
  ids : s 234 = (B.ids : ℤ)
  output : s 235 = (B.out : ℤ)
  rank : s 236 = (c.n₀ : ℤ)
  scale : s 237 = c.e
  numerator : s 238 = c.b
  denominator : s 239 = c.q

/-- Register convention immediately after DistinctRows. -/
structure Header (B : Buffers) (c : Scalars) (p n u k : ℕ) (s : Memory) : Prop where
  extra : Extra B c p s
  raw : s 211 = (u : ℤ)
  stride : s 212 = (n : ℤ)
  dense : s 217 = (B.rows.dest : ℤ)
  count : s 22 = (k : ℤ)

variable {p n : ℕ}

structure Resident (B : Buffers) (c : Scalars) (X : IntTable p n) (y : Fin p → ℤ)
    (xs : List (Coeff n)) (s : Memory) : Prop where
  header : Header B c p n xs.length (distinct xs).length s
  matrix : TableAt s B.matrix X
  target : RowAt s B.target y
  rows : TableAt s B.rows.dest (distinct xs).get

/-- Capacities are all specified with the raw count. These are spatial
conditions only. Score and ID storage can reuse the packing scratch. -/
structure Layout (W : Window) (B : Buffers) (p n u : ℕ) : Prop where
  scoring : ScoreRAM.TableLayout W B.matrix B.target B.rows.dest B.scores p n u
  idsHigh : 258 ≤ B.ids
  outHigh : 258 ≤ B.out
  idsEnd : B.ids + u ≤ W.hi
  outEnd : B.out + u*n ≤ W.hi
  scoreIDs : Disjoint (rg B.scores u) (rg B.ids u)
  rowsIDs : Disjoint (rg B.rows.dest (u*n)) (rg B.ids u)
  rowsOut : Disjoint (rg B.rows.dest (u*n)) (rg B.out (u*n))
  scoreOut : Disjoint (rg B.scores u) (rg B.out (u*n))
  idsOut : Disjoint (rg B.ids u) (rg B.out (u*n))

/-- Data bounds are for the cost proof only. -/
structure Bounds (c : Scalars) (X : IntTable p n) (y : Fin p → ℤ)
    (xs : List (Coeff n)) (w : ℕ) : Prop where
  matrix : FitsTable w X
  target : Fits w y
  rows : FitsTable w xs.get
  rank : c.n₀.size ≤ w
  scale : bits c.e ≤ w
  numerator : bits c.b ≤ w
  denominator : bits c.q ≤ w

/-- Maximum magnitude length of the actual inputs, without scratch cells. -/
def dataWidth (c : Scalars) (X : IntTable p n) (y : Fin p → ℤ)
    (xs : List (Coeff n)) : ℕ :=
  max (max (DedupPayload.dataWidth X) (digits (DedupPayload.peak y p)))
    (max (DedupPayload.dataWidth xs.get)
      (max (max (digits c.n₀) (digits c.e.natAbs))
        (max (digits c.b.natAbs) (digits c.q.natAbs))))

def payload (p n w : ℕ) := ScoreRAM.scoreWidth w p n + 4*w

def width (p n u w : ℕ) :=
  (w+1)*n + w + digits u + 3*(2*(2*w + digits n + 1) + digits p + 4*w) + digits n + 10

theorem width_eq (p n u w : ℕ) :
    width p n u w = (w+1)*n + w + u.size + 3*payload p n w + n.size + 10 := by
  simp only [width, digits_eq]
  rfl

def window (H p n u w : ℕ) : Window := ⟨258, H, width p n u w, by decide⟩

variable {W : Window} {B : Buffers} {c : Scalars} {u w k : ℕ}
  {s v : Memory} {X : IntTable p n} {y : Fin p → ℤ} {xs : List (Coeff n)}

theorem Extra.keep (h : Extra B c p s) (fr : ∀ a, 230 ≤ a → a ≤ 239 → v a = s a) :
    Extra B c p v :=
  ⟨(fr _ (by decide) (by decide)).trans h.ambient, (fr _ (by decide) (by decide)).trans h.matrix,
    (fr _ (by decide) (by decide)).trans h.target, (fr _ (by decide) (by decide)).trans h.scores,
    (fr _ (by decide) (by decide)).trans h.ids, (fr _ (by decide) (by decide)).trans h.output,
    (fr _ (by decide) (by decide)).trans h.rank, (fr _ (by decide) (by decide)).trans h.scale,
    (fr _ (by decide) (by decide)).trans h.numerator,
    (fr _ (by decide) (by decide)).trans h.denominator⟩

theorem dataWidth_le_iff : dataWidth c X y xs ≤ w ↔ Bounds c X y xs w := by
  simp only [dataWidth, digits_eq, max_le_iff, DedupPayload.dataWidth_le_iff,
    DedupPayload.peak_fits]
  constructor
  · exact fun h => ⟨h.1.1, fun i => h.1.2 i i.isLt, h.2.1, h.2.2.1.1, h.2.2.1.2,
      h.2.2.2.1, h.2.2.2.2⟩
  · exact fun h => ⟨⟨h.matrix, fun i _ => h.target i⟩, h.rows, ⟨h.rank, h.scale⟩,
      h.numerator, h.denominator⟩

theorem bounds_data (c : Scalars) (X : IntTable p n) (y : Fin p → ℤ)
    (xs : List (Coeff n)) : Bounds c X y xs (dataWidth c X y xs) :=
  dataWidth_le_iff.mp le_rfl

theorem Bounds.kept (h : Bounds c X y xs w) : FitsTable w (TableRows.distinct xs).get := by
  intro i
  obtain ⟨j, eq⟩ := List.mem_iff_get.mp (TableRows.mem_distinct.mp (List.get_mem _ i))
  rw [← eq]
  exact h.rows j

theorem Bounds.products (h : Bounds c X y xs w) :
    bits ((c.n₀ : ℤ) * c.n₀) ≤ 2*w ∧
    bits ((c.n₀ : ℤ) * c.n₀ * c.n₀) ≤ 3*w ∧ bits c.cubic ≤ 4*w := by
  have rank : bits (c.n₀ : ℤ) ≤ w := h.rank
  have two := (bits_mul_bound _ _).trans (Nat.add_le_add rank rank)
  have three := (bits_mul_bound _ _).trans (Nat.add_le_add two rank)
  have four := (bits_mul_bound _ _).trans (Nat.add_le_add three h.numerator)
  unfold Scalars.cubic
  omega

theorem Bounds.trim (h : Bounds c X y xs w) (B : Buffers) :
    TrimRAM.Bounds (params B c xs.length) (ScoreRAM.scores X y (distinct xs).get)
      (payload p n w) := by
  have le : w ≤ payload p n w := by unfold payload; omega
  exact ⟨fun i => (ScoreRAM.score_bits h.matrix h.target (h.kept i)).trans (Nat.le_add_right ..),
    h.scale.trans le, h.products.2.2.trans (Nat.le_add_left ..), h.denominator.trans le⟩

theorem Layout.score (l : Layout W B p n u) (hk : k ≤ u) :
    ScoreRAM.TableLayout W B.matrix B.target B.rows.dest B.scores p n k := by
  have a := l.scoring
  have sub := Nat.mul_le_mul_right n hk
  exact ⟨a.xHigh, a.vHigh, a.zHigh, a.outHigh, a.xEnd, a.vEnd,
    (Nat.add_le_add_left sub _).trans a.zEnd, (Nat.add_le_add_left hk _).trans a.outEnd,
    a.xFree.mono_right (rg_mono hk), a.vFree.mono_right (rg_mono hk),
    a.zFree.mono (rg_mono sub) (rg_mono hk)⟩

theorem Layout.trim (l : Layout W B p n u) (c : Scalars) (hk : k ≤ u)
    (wide : width p n u w ≤ W.width) :
    TrimRAM.TableLayout W (params B c u) B.rows.dest B.out k n (payload p n w) := by
  have a := l.score hk
  have sub := Nat.mul_le_mul_right n hk
  rw [width_eq] at wide
  exact ⟨⟨a.outHigh, l.idsHigh, a.outEnd, (Nat.add_le_add_left hk _).trans l.idsEnd,
    l.scoreIDs.mono (rg_mono hk) (rg_mono hk), by rw [exp_eq]; omega⟩,
    a.zHigh, l.outHigh, a.zEnd, (Nat.add_le_add_left sub _).trans l.outEnd, by omega,
    l.rowsIDs.mono (rg_mono sub) (rg_mono hk), l.rowsOut.mono (rg_mono sub) (rg_mono sub),
    l.scoreOut.mono (rg_mono hk) (rg_mono sub), l.idsOut.mono (rg_mono hk) (rg_mono sub)⟩

theorem score_wide (wide : width p n u w ≤ W.width) :
    ScoreRAM.scoreWidth w p n ≤ (W.env 0).width := by
  rw [width_eq, payload] at wide
  simp only [Window.env]
  omega

theorem pack_wide {b : ℕ} (wide : width p n u w ≤ W.width) (le : b ≤ w) :
    DistinctRows.width u n b ≤ W.width := by
  have h := Nat.mul_le_mul_right n (Nat.add_le_add_right le 1)
  rw [DistinctRows.width_eq, PackRows.keyBits]
  rw [width_eq] at wide
  omega

#print axioms params
#print axioms DedupPayload.dataWidth
#print axioms digits
#print axioms width
#print axioms dataWidth
#print axioms bounds_data
#print axioms Layout.trim

end CVPRelease.TabSelect
