import ExactCVP.ReleaseWarmClearRun

/-!
# The two consumers of a cleared instance

The score table has stride n. The Gram table has stride m. All readback
functions below refer only to the output memory and the public layout.
-/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

open GramScale (columns rhs)
open CVPBase.Distance (denominator clear)

variable {s : Memory} {p m n b f : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {d : WarmTargets.Bases} {w : Fin n → Bool}

/-- Actual inputs for the column-major Gram recurrence. -/
def readX (s : Memory) (p m n : ℕ) : GramCore.Data m n :=
  Edge.tableView s (gramBase p m n) n m

def readV (s : Memory) (p m n : ℕ) : GramCore.Column m :=
  Edge.rowView s (gramBase p m n + n*m) m

/-- Recover a rational target from the scoring slice and its saved denominator. -/
def readTarget (s : Memory) (p m n : ℕ) : Fin m → ℚ :=
  fun i => (s (scoreBase p m n + m*n + i.val) : ℚ) / (s (scaleAt p m n) : ℚ)

def observe (s : Memory) (f m n : ℕ) :=
  ((readTarget s (leftBase f n) m n, readTarget s (rightBase f m n) m n),
    Edge.rowView s f n)

namespace Cleared

variable (h : Cleared p B t s)
include h

theorem originals : WarmTargets.MatrixAt s p B ∧ WarmTargets.ArrayAt s (p+2*(m*n)) t := by
  have data := h.fields
  rw [DenomRAM.after_header, DenomRAM.flat_order, fractions, List.flatMap_append,
    WarmTargets.words_split] at data
  obtain ⟨mat, tgt⟩ := data
  change WordsAt s (p+(fractions (rows B)).length) (fractions (List.ofFn t)) at tgt
  rw [raw_length] at tgt
  exact ⟨(WarmTargets.matrix_words ..).mpr mat, (WarmTargets.array_words ..).mpr tgt⟩

theorem product :
    s (scaleAt p m n) = (DenomRAM.product (DenomRAM.pairs B t) : ℤ) ∧
    s (scaleAt p m n) = (denominator B t : ℤ) ∧ 0 < s (scaleAt p m n) := by
  rw [h.scale, DenomRAM.public_inputDen, Twice.inputDen_eq]
  exact ⟨rfl, rfl, Int.natCast_pos.mpr (CVPBase.Distance.denominator_pos ..)⟩

theorem equation (i : Fin (m*n+m)) :
    let a := DenomRAM.flatRats B t i
    s (scoreBase p m n+i.val) * a.den = a.num * s (scaleAt p m n) := by
  rw [h.integers i, h.product.1]
  exact DenomRAM.scaled_exact (DenomRAM.pairs B t) i

theorem twice {v u : Fin m → ℚ} (placement : Twice.Placement t v u) :
    WordsAt s (scoreBase p m n) (DenomRAM.packed (Twice.prepare B t v u)) := by
  rw [← DenomRAM.packed_eq placement]
  exact Edge.rowAt_iff_words.mp h.integers

theorem rows :
    TableAt s (scoreBase p m n) (GramRebase.matrix (columns B t)) ∧
    RowAt s (scoreBase p m n + m*n) (rhs B t) := by
  constructor
  · intro i j
    rw [Nat.add_assoc]
    exact (h.integers (Fin.castAdd m (DenomRAM.offset i j))).trans
      ((DenomRAM.public_scaled B t _).trans
        (congrArg (clear _) (DenomRAM.matrix_index B t i j)))
  · intro i
    rw [Nat.add_assoc]
    exact (h.integers (Fin.natAdd (m*n) i)).trans
      ((DenomRAM.public_scaled B t _).trans
        (congrArg (clear _) (DenomRAM.target_index B t i)))

theorem scoring :
    TableAt s (scoreBase p m n) (ScoreRAM.clearedX B t) ∧
    RowAt s (scoreBase p m n + m*n) (ScoreRAM.clearedV B t) := by
  unfold ScoreRAM.clearedX ScoreRAM.clearedV
  rw [← Twice.inputDen_eq]
  exact h.rows

theorem gram :
    readX s p m n = columns B t ∧ readV s p m n = rhs B t ∧
    GramRebase.Represents (readX s p m n) (readV s p m n) (s (scaleAt p m n)) B t := by
  have hx : readX s p m n = columns B t := funext fun j => funext (h.packed.col j)
  have hv : readV s p m n = rhs B t := funext h.packed.target
  refine ⟨hx, hv, ?_⟩
  rw [hx, hv, h.scale]
  exact GramRebase.original B t

theorem target : readTarget s p m n = t := by
  funext i
  have entry := h.scoring.2 i
  unfold readTarget
  rw [entry, h.product.2.1, Int.cast_natCast, ScoreRAM.clearedV,
    CVPBase.Distance.clear_eq _ (CVPBase.Distance.target_dvd B t i)]
  exact mul_div_cancel_left₀ _ (GramScale.pos B t).ne'

theorem output_bits (fields : WarmTargets.Widths b B t) :
    let k := DenomRAM.workBits (m*n+m) b
    bits (s (scaleAt p m n)) ≤ k ∧
    (∀ i : Fin (m*n+m), bits (s (scoreBase p m n+i.val)) ≤ k) ∧
    GramRAM.Small k (readX s p m n) (readV s p m n) := by
  intro k
  have fit := DenomRAM.payload_le (pair_fits fields)
  rw [h.product.1, h.gram.1, h.gram.2.1]
  exact ⟨(DenomRAM.product_bits _).trans fit,
    fun i => by rw [h.integers i]; exact (DenomRAM.scaled_bits ..).trans fit,
    gram_small fields⟩

end Cleared

theorem Result.read (h : Result d f b B t w s) :
    observe s f m n = (queries B t w, bitLift w) :=
  Prod.ext (Prod.ext h.left.target h.right.target) (funext h.shift)

/-- Use the same retained basis to interpret each scale separately. -/
theorem Result.scoring (h : Result d f b B t w s) :
    let l := scoreBase (leftBase f n) m n
    let r := scoreBase (rightBase f m n) m n
    let y := queries B t w
    TableAt s l (ScoreRAM.clearedX B y.1) ∧ RowAt s (l+m*n) (ScoreRAM.clearedV B y.1) ∧
    TableAt s r (ScoreRAM.clearedX B y.2) ∧ RowAt s (r+m*n) (ScoreRAM.clearedV B y.2) :=
  ⟨h.left.scoring.1, h.left.scoring.2, h.right.scoring⟩

#print axioms observe
#print axioms Cleared.twice
#print axioms Cleared.equation
#print axioms Cleared.gram
#print axioms Result.read
#print axioms Result.scoring

end CVPRelease.WarmClear
