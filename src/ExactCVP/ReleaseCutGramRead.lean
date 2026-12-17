import ExactCVP.ReleaseCutGramPlaced

/-!
# Rational query data read from the returned integer memory

The table uses the Gram ABI, with each column contiguous and the target
last. The public denominator product is a parameter of the mathematical
decoder. The code has no input register for it and may overwrite 220.
-/

namespace CVPRelease.CutGram

open LinftySVP.Algorithm (bits Memory)
open GramCore (Column Data Table)
open GramRAM
open RationalChart (projectOff)
open Spec (Basis cvpBits)

variable {p q m n k : ℕ} {A : Data m n} {t : Column m} {T : Table m n}
  {x : Memory} {B : Basis m n} {v : Fin m → ℚ}

/-- A decoder only needs the word lookup function of the memory. -/
def readRow (x : ℕ → ℤ) (p m : ℕ) : Column m := fun a => x (p+a.val)

/-- Reconstruct every slot, including columns on the frozen side. -/
def readTable (x : ℕ → ℤ) (p m n : ℕ) : Table m n :=
  ⟨x 214, fun j => readRow x (p+j.val*m) m, readRow x (p+n*m) m⟩

theorem table_eq (h : Snapshot p q A t T k x) : readTable x p m n = T := by
  have cols : (fun j : Fin n => readRow x (p+j.val*m) m) = T.cols :=
    funext fun j => funext (h.ys.col j)
  have last : readRow x (p+n*m) m = T.target := funext h.ys.target
  rw [readTable, h.denom, cols, last]

/-- Use the advanced residual pointer and the returned scale. -/
def readColumn (x : ℕ → ℤ) (D m j : ℕ) : Fin m → ℚ :=
  GramInteger.unscale (x 214 * D) (readRow x ((x 211).toNat+j*m) m)

def readProjection (x : ℕ → ℤ) (D m r : ℕ) : Basis m r :=
  fun a j => readColumn x D m j.val a

/-- The target follows the number of active columns in 216. -/
def readTarget (x : ℕ → ℤ) (D m : ℕ) : Fin m → ℚ :=
  readColumn x D m (x 216).toNat

theorem read_column (h : Snapshot p q A t T k x) (D : ℕ) (j : Fin (n-k)) :
    readColumn x D m j.val = GramInteger.unscale (T.denom * D) (T.cols (Pick.offset k j)) := by
  have col : readRow x (p+(k+j.val)*m) m = T.cols (Pick.offset k j) :=
    funext (h.ys.col (Pick.offset k j))
  rw [readColumn, h.denom, h.pivot, Int.toNat_natCast, Nat.add_assoc, ← Nat.add_mul, col]

theorem read_target (h : Snapshot p q A t T k x) (D : ℕ) (hk : k ≤ n) :
    readTarget x D m = GramInteger.unscale (T.denom * D) T.target := by
  have last : readRow x (p+n*m) m = T.target := funext h.ys.target
  rw [readTarget, readColumn, h.count, h.denom, h.pivot, Int.toNat_natCast, Int.toNat_natCast,
    Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hk, last]

/-- The public payload bounds the cleared integers, independently of the
order in which the caller packs them. No second array of rationals is required. -/
theorem cleared_small (B : Basis m n) (v : Fin m → ℚ) :
    Small (cvpBits B v).length (GramScale.columns B v) (GramScale.rhs B v) := by
  have bound (i : Fin (m*n+m)) := (DenomRAM.scaled_bits (DenomRAM.pairs B v) i).trans
    (DenomRAM.public_payload B v)
  constructor
  · intro j a
    have h := bound (Fin.castAdd m (DenomRAM.offset a j))
    rw [DenomRAM.public_scaled, DenomRAM.matrix_index] at h
    exact h
  · intro a
    have h := bound (Fin.natAdd (m*n) a)
    rw [DenomRAM.public_scaled, DenomRAM.target_index] at h
    exact h

/-- The input bit contribution in the field budget pays for the extra
denominator factor. All reduced query components fit in the same field. -/
theorem query_width (hB : LinearIndependent ℚ B.col) (v : Fin m → ℚ) (hk : k ≤ n) :
    let b := GramActual.field m n (cvpBits B v).length
    bits (GramScale.common B v k) ≤ b ∧
    (∀ a j, Spine.Fits b (GramScale.projection B v k a j)) ∧
    ∀ a, Spine.Fits b (GramScale.target B v k a) := by
  intro b
  have small := cleared_small B v
  have store := GramInteger.run_bounded (B := (cvpBits B v).length)
    (GramScale.independent B v hB) small.1 small.2 k
  have den := (DenomRAM.product_bits (DenomRAM.pairs B v)).trans (DenomRAM.public_payload B v)
  rw [DenomRAM.public_inputDen] at den
  have common : bits (GramScale.common B v k) ≤ b := by
    dsimp only [b]
    rw [GramActual.field_eq, Nat.add_comm]
    exact GramInteger.mul_size store.denom den
  have le : GramInteger.storeBits m n (cvpBits B v).length ≤ b := by
    dsimp only [b]
    rw [GramActual.field_eq]
    exact Nat.le_add_left ..
  have nz := (GramScale.scaled_table B v hB hk).1.ne'
  exact ⟨common, fun a j => GramInteger.div_fits ((store.cols (Pick.offset k j) a).trans le)
    common nz, fun a => GramInteger.div_fits ((store.target a).trans le) common nz⟩

/-- One physical table gives the entire integer state and the exact
rational query. The target need not lie in the column span. -/
structure Readback (p q : ℕ) (B : Basis m n) (v : Fin m → ℚ) (k : ℕ) (x : Memory) : Prop where
  snapshot : Snapshot p q (GramScale.columns B v) (GramScale.rhs B v) (GramScale.tab B v k) k x
  table : readTable x p m n = GramScale.tab B v k
  scale : x 214 * Twice.inputDen B v = GramScale.common B v k
  positive : 0 < x 214 * Twice.inputDen B v
  projection : readProjection x (Twice.inputDen B v) m (n-k) = Projector.image B k
  target : readTarget x (Twice.inputDen B v) m = projectOff B k v
  widths : let b := GramActual.field m n (cvpBits B v).length
    bits (x 214 * Twice.inputDen B v) ≤ b ∧
    (∀ a j, Spine.Fits b (readProjection x (Twice.inputDen B v) m (n-k) a j)) ∧
    ∀ a, Spine.Fits b (readTarget x (Twice.inputDen B v) m a)

/-- First identify the values decoded from the actual machine words.
Then apply the rational scaling identities to precisely those values. -/
theorem recover (hB : LinearIndependent ℚ B.col) (hk : k ≤ n)
    (h : Snapshot p q (GramScale.columns B v) (GramScale.rhs B v) (GramScale.tab B v k) k x) :
    Readback p q B v k x := by
  have proj : readProjection x (Twice.inputDen B v) m (n-k) = GramScale.projection B v k := by
    ext a j
    exact congrFun (read_column h (Twice.inputDen B v) j) a
  have tgt : readTarget x (Twice.inputDen B v) m = GramScale.target B v k :=
    read_target h _ hk
  have d : x 214 * Twice.inputDen B v = GramScale.common B v k := by rw [h.denom]; rfl
  obtain ⟨cols, last⟩ := GramScale.recover B v hB hk
  refine ⟨h, table_eq h, d, ?_, proj.trans cols, tgt.trans last, ?_⟩
  · rw [d]
    exact (GramScale.scaled_table B v hB hk).1
  · rw [d, proj, tgt]
    exact query_width hB v hk

#print axioms readRow
#print axioms readTable
#print axioms readColumn
#print axioms readProjection
#print axioms readTarget
#print axioms cleared_small
#print axioms query_width
#print axioms recover
end CVPRelease.CutGram
