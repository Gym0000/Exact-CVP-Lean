import ExactCVP.ReleaseWarmTargetsPlaced

/-! # Exact correspondence with the library's flat rational word arrays -/

namespace CVPRelease.WarmTargets

open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm renaming Program → Host, State → Cpu, run → executeFor,
  addressBits → addrBits, Memory → Mem, bits → wordBits
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec ActualTags

variable {W : Window} {s : Mem} {m n b p : ℕ} {d : Bases}
  {B : Basis m n} {t : Fin m → ℚ} {w : Fin n → Bool}

theorem words_split {xs ys : List ℤ} :
    WordsAt s p (xs ++ ys) ↔ WordsAt s p xs ∧ WordsAt s (p+xs.length) ys := by
  refine ⟨?_, fun h => OutStream.words_append h.1 h.2⟩
  induction xs generalizing p with
  | nil => exact fun h => ⟨wordsAt_nil _ _, h⟩
  | cons x xs ih =>
    intro h
    obtain ⟨head, rest⟩ := wordsAt_cons.mp h
    obtain ⟨left, right⟩ := ih rest
    refine ⟨wordsAt_cons.mpr ⟨head, left⟩, ?_⟩
    rw [List.length_cons, show p+(xs.length+1) = p+1+xs.length by omega]
    exact right

theorem array_words (t : Fin m → ℚ) (s : Mem) (p : ℕ) :
    ArrayAt s p t ↔ WordsAt s p (fractions (List.ofFn t)) := by
  induction m generalizing p with
  | zero =>
    rw [List.ofFn_zero]
    exact ⟨fun _ => wordsAt_nil _ _, fun _ i => Fin.elim0 i⟩
  | succ m ih =>
    rw [List.ofFn_succ, Wire.fractions_cons, wordsAt_cons, wordsAt_cons,
      ← ih (fun i => t i.succ)]
    constructor
    · intro h
      refine ⟨(h 0).num, (h 0).den, fun i => ?_⟩
      rw [show p+1+1+2*i.val = p+2*i.succ.val by simp; omega]
      exact h i.succ
    · rintro ⟨head, den, tail⟩
      refine Fin.cases ⟨head, den⟩ (fun i => ?_)
      rw [show p+2*i.succ.val = p+1+1+2*i.val by simp; omega]
      exact tail i

theorem matrix_words (B : Basis m n) (s : Mem) (p : ℕ) :
    MatrixAt s p B ↔ WordsAt s p (fractions (rows B)) := by
  induction m generalizing p with
  | zero =>
    have empty : rows B = [] := by simp [rows]
    rw [empty]
    exact ⟨fun _ => wordsAt_nil _ _, fun _ i => Fin.elim0 i⟩
  | succ m ih =>
    let tail : Basis m n := fun i => B i.succ
    have split : fractions (rows B) =
        fractions (List.ofFn (B 0)) ++ fractions (rows tail) := by
      exact (congrArg fractions (Wire.rows_succ B)).trans List.flatMap_append
    rw [split, words_split, Wire.fractions_length, List.length_ofFn,
      ← array_words, ← ih tail]
    constructor
    · intro h
      refine ⟨by simpa using h 0, fun i => ?_⟩
      have eq : p+2*n+2*n*i.val = p+2*n*i.succ.val := by
        rw [Fin.val_succ, Nat.mul_succ]
        omega
      rw [eq]
      exact h i.succ
    · rintro ⟨head, rest⟩
      refine Fin.cases (by simpa using head) (fun i => ?_)
      have eq : p+2*n*i.succ.val = p+2*n+2*n*i.val := by
        rw [Fin.val_succ, Nat.mul_succ]
        omega
      rw [eq]
      exact rest i

theorem qm_iff (B : Basis m n) (s : Mem) (p : ℕ) :
    WordsAt s p (qm B) ↔ MatrixAt s p B := by
  rw [matrix_words, OutStream.fractions_rows_eq_qm]

theorem field_widths (B : Basis m n) (t : Fin m → ℚ) : Widths (cvpBits B t).length B t := by
  have bound := Wire.cvpBits_bounds B t
  exact ⟨bound.matrix, bound.target⟩

theorem array_bound {a : Fin m → ℚ} (f : ∀ i, Fits b (a i)) :
    OutStream.Widths (fractions (List.ofFn a)) b := by
  apply OutStream.fraction_widths
  intro q hq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  exact f i

/-- Input and output use the very same numerator/denominator order as the
public CVP fields. The width certificates can be used directly by OutStream. -/
theorem targets_words (place : Layout W d m n) (wide : width n b ≤ W.width)
    (fields : Widths b B t) (args : Regs s d n m)
    (mat : WordsAt s d.matrix (qm B)) (tgt : WordsAt s d.target (fractions (List.ofFn t)))
    (tape : TapeRAM.Resident s d.tape w) :
    Runs W targets s (ticks m n b) (writes d.left d.right m) (fun z =>
      Result d b B t w z ∧
      WordsAt z d.left (fractions (List.ofFn (queries B t w).1)) ∧
      WordsAt z d.right (fractions (List.ofFn (queries B t w).2)) ∧
      OutStream.Widths (fractions (List.ofFn (queries B t w).1)) (width n b) ∧
      OutStream.Widths (fractions (List.ofFn (queries B t w).2)) (halfBits n b)) := by
  have src : Inputs s d B t w := ⟨(qm_iff ..).mp mat, (array_words ..).mpr tgt, tape⟩
  apply (targets_runs place wide fields args src).result
  intro z _ out
  exact ⟨out, (array_words ..).mp out.left, (array_words ..).mp out.right,
    array_bound out.leftBits, array_bound out.rightBits⟩

#print axioms array_words
#print axioms matrix_words
#print axioms targets_words

end CVPRelease.WarmTargets
