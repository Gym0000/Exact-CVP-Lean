import ExactCVP.ReleaseWeightJoinSetup

/-! # Projected scores, with width bounds taken only from input words -/

namespace CVPRelease.WeightJoin

open LinftySVP.Algorithm (Memory bits addressBits State Program Instr run instructionCost space init)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open WeighAll (Fraction)
open Spec (Basis Coeff)

open GramScale (array tab common numerator)
open ScalarBounds (ratBits)

variable {W : Window} {s : Memory} {p m n k w e f b : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {xs : List (Coeff (n-k))} {Q : ℚ}

abbrev Input (p : ℕ) (B : Basis m n) (t : Fin m → ℚ) (k : ℕ)
    (xs : List (Coeff (n-k))) (Q : ℚ) (b : ℕ) :=
  Entry p (array B t k) (tab B t k).target xs.get (common B t k) Q b

/-- Data budgets for ordinary entries, the original scale and the two fields of Q. -/
structure Bounds (B : Basis m n) (t : Fin m → ℚ) (k : ℕ)
    (xs : List (Coeff (n-k))) (Q : ℚ) (w e f : ℕ) : Prop where
  matrix : Edge.FitsTable w (array B t k)
  target : Edge.Fits w (tab B t k).target
  children : Edge.FitsTable w xs.get
  scale : bits (common B t k) ≤ e
  variance : ratBits Q ≤ f

/-- Data-dependent budget for the caller who has no external width estimate.
The program never reads this proof parameter. -/
def rowBits {h : ℕ} (x : Fin h → ℤ) := Prefix.costBits (List.ofFn x)

def tableBits {h l : ℕ} (x : Split.IntTable l h) :=
  Prefix.costBits ((List.ofFn x).flatMap List.ofFn)

def inputBits (B : Basis m n) (t : Fin m → ℚ) (k : ℕ) (xs : List (Coeff (n-k))) :=
  max (tableBits (array B t k)) (max (rowBits (tab B t k).target) (tableBits xs.get))

theorem row_bound {h : ℕ} (x : Fin h → ℤ) {l : ℕ} (le : rowBits x ≤ l) : Edge.Fits l x :=
  fun i => (Prefix.le_costBits (List.mem_ofFn.mpr ⟨i, rfl⟩)).trans le

theorem table_bound {h l : ℕ} (x : Split.IntTable l h) (le : tableBits x ≤ w) :
    Edge.FitsTable w x :=
  fun i j => (Prefix.le_costBits (List.mem_flatMap.mpr
    ⟨x i, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_ofFn.mpr ⟨j, rfl⟩⟩)).trans le

theorem input_bounds (B : Basis m n) (t : Fin m → ℚ) (k : ℕ) (xs : List (Coeff (n-k))) (Q : ℚ) :
    Bounds B t k xs Q (inputBits B t k xs) (bits (common B t k)) (ratBits Q) :=
  ⟨table_bound _ (le_max_left ..), row_bound _ ((le_max_left ..).trans (le_max_right ..)),
    table_bound _ ((le_max_right ..).trans (le_max_right ..)), le_rfl, le_rfl⟩

/-- The computed words and their actual widths at the return from tableText. -/
structure Scored (p w : ℕ) (B : Basis m n) (t : Fin m → ℚ) (k : ℕ)
    (xs : List (Coeff (n-k))) (s : Memory) : Prop where
  ptr : s 224 = (rowBase p m (n-k) : ℤ)
  base : s 216 = (scoreBase p m (n-k) xs.length : ℤ)
  raw : Raw (scoreBase p m (n-k) xs.length) (Weighted.input B t k xs.get) s
  sizes : ∀ i : Fin xs.length,
    bits (s (scoreBase p m (n-k) xs.length + i.val)) ≤ ScoreRAM.scoreWidth w m (n-k)

theorem score_run (full : LinearIndependent ℚ B.col) (hk : k ≤ n) (pos : 0 < xs.length)
    (high : 258 ≤ p) (top : limit (scoreBase p m (n-k) xs.length) xs.length ≤ W.hi)
    (size : Bounds B t k xs Q w e f) (wide : ScoreRAM.scoreWidth w m (n-k) ≤ (W.env 0).width)
    (entry : Input p B t k xs Q b s) :
    Runs W prepare s (11 + ScoreRAM.tableTicks xs.length m (n-k))
      (prepareWrites (scoreBase p m (n-k) xs.length) xs.length) (Scored p w B t k xs) := by
  have layout := score_layout high top
  apply (start_run high top pos entry).seq
  rintro u _ ⟨args, ptr⟩
  apply (Weighted.table B t full hk xs.get layout args size.matrix size.target size.children
    wide).result
  intro z fr cells
  have lo := layout.outHigh
  exact ⟨(fr 224 (by rw [ScoreRAM.mem_tableWrites]; omega)).trans ptr,
    (fr 216 (by rw [ScoreRAM.mem_tableWrites]; omega)).trans args.args.dest,
    fun i => (cells i).1, fun i => (cells i).2⟩

theorem square_bits {D : ℤ} (hd : bits D ≤ e) : bits (D*D) ≤ 2*e :=
  (LinftySVP.Algorithm.bits_mul_bound _ _).trans (by omega)

/-- This estimate applies to the unreduced fields, even when the score is zero. -/
theorem Scored.fields (res : Scored p w B t k xs s)
    (full : LinearIndependent ℚ B.col) (hk : k ≤ n) (hd : bits (common B t k) ≤ e)
    (i : Fin xs.length) :
    WeighAll.fieldBits (Weighted.input B t k xs.get i) ≤ pairWidth w m (n-k) e := by
  apply WeighAll.fieldBits_le.mpr
  constructor
  · rw [← res.raw i]
    exact (res.sizes i).trans (le_max_left ..)
  · change bits ((Weighted.input B t k xs.get i).den : ℤ) ≤ _
    rw [(Weighted.input_spec B t full hk xs.get i).2]
    exact (square_bits hd).trans (le_max_right ..)

#print axioms inputBits
#print axioms row_bound
#print axioms table_bound
#print axioms square_bits
#print axioms input_bounds
#print axioms score_run
#print axioms Scored.fields
end CVPRelease.WeightJoin
