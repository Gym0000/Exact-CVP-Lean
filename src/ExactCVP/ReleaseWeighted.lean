import ExactCVP.ReleaseGramActual
import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseReverseRAM
import ExactCVP.ReleasePickTicket

/-!
# Reusing the integer distance evaluator for a shared suffix table

A correct score is an unreduced pair. No division by the large common
denominator is necessary before the integer-series routine consumes it.
The row index and cumulative addresses retain the child list order.
-/
namespace CVPRelease.Weighted
open GramScale
open RSA.RAM.Lib.Compose (Runs)
open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Layered.Main (Window)
open Spec (Basis Coeff)
open WeighAll (Fraction)
open CVP.IntegerAveraging

variable {m n k N d l a b c p q r w out : ℕ} (B : Basis m n) (t : Fin m → ℚ)

def divisor (k : ℕ) := (common B t k) * (common B t k)

def input (k : ℕ) (xs : Fin N → Coeff (n-k)) (i : Fin N) : Fraction :=
  let D := (divisor B t k).toNat
  if h : 0 < D then ⟨numerator B t k (xs i),D,h⟩ else ⟨0,1,Nat.zero_lt_one⟩

theorem positive (full : LinearIndependent ℚ B.col) (hk : k ≤ n) : 0 < divisor B t k :=
  mul_pos (scaled_table B t full hk).1 (scaled_table B t full hk).1

theorem input_spec (full : LinearIndependent ℚ B.col) (hk : k ≤ n)
    (xs : Fin N → Coeff (n-k)) (i : Fin N) :
    (input B t k xs i).num = numerator B t k (xs i) ∧
      ((input B t k xs i).den:ℤ) = divisor B t k := by
  have pos := positive B t full hk
  simp only [input,dite_eq_left (show 0 < (divisor B t k).toNat by omega)]
  exact ⟨trivial,Int.toNat_of_nonneg pos.le⟩

theorem score_eq (k : ℕ) (z : Coeff (n-k)) :
    ScoreRAM.score (array B t k) (tab B t k).target z = numerator B t k z := by
  simp only [ScoreRAM.score,ScoreRAM.square,ScoreRAM.dot,numerator,GramScale.residual,GramCore.dot_eq,
    pow_two]

theorem values (A : Basis m (15*d+l)) (full : LinearIndependent ℚ A.col)
    (hk : k ≤ 15*d+l) (xs : Fin N → Coeff (15*d+l-k)) :
    WeighAll.values (input A t k xs) = RationalReader.score A t xs :=
  GramScale.values t A full hk xs _ (input_spec A t full hk xs)

variable {W : Window} {s : Memory}

theorem table (full : LinearIndependent ℚ B.col) (hk : k ≤ n)
    (xs : Fin N → Coeff (n-k))
    (layout : ScoreRAM.TableLayout W p q r out m (n-k) N)
    (args : ScoreRAM.TableInput p q r out (array B t k) (tab B t k).target xs s)
    (mat : Edge.FitsTable w (array B t k)) (tgt : Edge.Fits w (tab B t k).target)
    (rows : Edge.FitsTable w xs) (wide : ScoreRAM.scoreWidth w m (n-k) ≤ (W.env 0).width) :
    Runs W ScoreRAM.tableText s (ScoreRAM.tableTicks N m (n-k)) (ScoreRAM.tableWrites out N)
      (fun u => ∀ i : Fin N, u (out+i.val) = (input B t k xs i).num ∧
        bits (u (out+i.val)) ≤ ScoreRAM.scoreWidth w m (n-k)) := by
  apply (ScoreRAM.table_run layout args mat tgt rows wide).result
  intro u _ h i
  exact ⟨(h.values i).trans ((score_eq B t k (xs i)).trans
    (input_spec B t full hk xs i).1.symm),h.bound i⟩

theorem prefixes (A : Basis m (15*d+l)) (full : LinearIndependent ℚ A.col)
    (hk : k ≤ 15*d+l) (xs : List (Coeff (15*d+l-k))) (pos : 0 < xs.length)
    (Q : ℚ) (n : ℕ)
    (ok : WeighAll.FullResult a b c (ScalarBounds.bits xs.length+Nat.pow n 3+3)
      (input A t k xs.get) pos (Fraction.ofRat Q) s) :
    let T := ReverseRAM.seriesTable A t xs pos Q n
    s 25 = (Suffix.total T : ℤ) ∧
      ∃ start, Prefix.PrefixResult start b c (List.ofFn (Suffix.lookup T)) s := by
  unfold ReverseRAM.seriesTable
  have sum := ok.sums
  have total := ok.total
  rw [values t A full hk,WeighAll.Fraction.value_ofRat] at sum total
  exact ⟨total,sum⟩

#print axioms input
#print axioms table
#print axioms prefixes
end CVPRelease.Weighted
