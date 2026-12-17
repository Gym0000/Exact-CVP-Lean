import ExactCVP.ReleaseInputRun

/-!
# Row-major rational data in the returned memory

The dimensions are the first two integer fields. The entries occupy successive
numerator and denominator cells starting at 32. Neither the statements about
indices nor the run producing the table require a nonempty matrix.
-/

namespace CVPRelease.Input

open CVPBase CVPBase.Encoding CVPBase.RAM
open RSA.RAM.Lib (WordsAt qm qw)
open RSA.RAM.Lib.Compose (wordsAt_cons)
open Spec (Basis fractions rows basisFields cvpBits)

variable {m n p : ℕ} {u : LinftySVP.Algorithm.Memory}

/-- The exact fields used by the public CVP encoder. -/
def fields (B : Basis m n) (t : Fin m → ℚ) : List ℤ :=
  basisFields B ++ fractions (List.ofFn t)

/-- Two dimensions followed by the rational matrix and target. -/
def fieldCount (m n : ℕ) := 2 + 2 * (m * n) + 2 * m

/-- Address of the first target numerator, or the end cursor for zero rows. -/
def targetBase (m n : ℕ) := 32 + 2 * (m * n)

/-- Two consecutive words recording a rational in canonical form. -/
def PairAt (u : LinftySVP.Algorithm.Memory) (p : ℕ) (q : ℚ) : Prop :=
  u p = q.num ∧ u (p + 1) = ↑q.den

theorem fractions_length (qs : List ℚ) : (fractions qs).length = 2 * qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change (q.num :: (q.den : ℤ) :: fractions qs).length = _
    rw [List.length_cons, List.length_cons, ih, List.length_cons]
    omega

theorem rows_length {α : Type} (a : Fin m → Fin n → α) : (rows a).length = m * n := by
  induction m with
  | zero => simp [rows]
  | succ m ih =>
    unfold rows
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn]
    rw [show (List.ofFn fun i : Fin m => List.ofFn (a i.succ)).flatten =
      rows (fun i : Fin m => a i.succ) from rfl, ih, Nat.succ_mul, Nat.add_comm]

theorem basis_rows_length (B : Basis m n) : (rows B).length = m * n :=
  rows_length (m := m) (n := n) (α := ℚ) B

theorem fields_length (B : Basis m n) (t : Fin m → ℚ) :
    (fields B t).length = fieldCount m n := by
  simp only [fields, basisFields, fractions_length, List.length_append, List.length_cons,
    List.length_nil, List.length_ofFn, basis_rows_length, fieldCount]

theorem fields_count_le (B : Basis m n) (t : Fin m → ℚ) :
    2 * fieldCount m n ≤ (cvpBits B t).length := by
  have h := count_le ((fields B t).map Signed.ofInt)
  rw [List.length_map, fields_length] at h
  exact h

/-- The public row encoding is also the input format of the RSA matrix kernels. -/
theorem matrix_words (B : Basis m n) : fractions (rows B) = qm B := by
  simp only [fractions, rows, qm, List.flatMap_def, List.map_flatten, List.map_ofFn,
    Function.comp_def, List.flatten_flatten, qw]

private theorem split_words {as bs : List ℤ} (h : WordsAt u p (as ++ bs)) :
    WordsAt u p as ∧ WordsAt u (p + as.length) bs := by
  induction as generalizing p with
  | nil => exact ⟨RSA.RAM.Lib.Compose.wordsAt_nil u p, h⟩
  | cons a as ih =>
    obtain ⟨ha, rest⟩ := wordsAt_cons.mp h
    obtain ⟨first, last⟩ := ih rest
    exact ⟨wordsAt_cons.mpr ⟨ha, first⟩, by simpa [Nat.add_assoc, Nat.add_comm 1] using last⟩

/-- Indexing consecutive rational pairs is valid even if earlier words are zero
and therefore absent from the sparse support. -/
theorem vector_pair (v : Fin m → ℚ) (h : WordsAt u p (fractions (List.ofFn v))) (i : Fin m) :
    PairAt u (p + 2 * i.val) (v i) := by
  induction m generalizing p with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [List.ofFn_succ] at h
    change WordsAt u p ((v 0).num :: ((v 0).den : ℤ) ::
      fractions (List.ofFn fun j : Fin m => v j.succ)) at h
    obtain ⟨head, h⟩ := wordsAt_cons.mp h
    obtain ⟨den, h⟩ := wordsAt_cons.mp h
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨head, den⟩
    · rw [Fin.val_succ, show p + 2 * (i.val + 1) = p + 1 + 1 + 2 * i.val by omega]
      exact ih _ h i

theorem matrix_pair (a : Fin m → Fin n → ℚ) (h : WordsAt u p (fractions (rows a)))
    (i : Fin m) (j : Fin n) :
    PairAt u (p + 2 * (i.val * n + j.val)) (a i j) := by
  induction m generalizing p with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    unfold rows at h
    rw [List.ofFn_succ, List.flatten_cons] at h
    have parts : WordsAt u p (fractions (List.ofFn (a 0)) ++
        fractions (rows fun i : Fin m => a i.succ)) := by
      unfold fractions at *
      rw [List.flatMap_append] at h
      exact h
    obtain ⟨first, rest⟩ := split_words parts
    rw [fractions_length, List.length_ofFn] at rest
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using vector_pair (a 0) first j
    · rw [Fin.val_succ, Nat.succ_mul i.val n, show p + 2 * (i.val * n + n + j.val) =
        p + 2 * n + 2 * (i.val * n + j.val) by omega]
      exact ih _ rest i

/-- The concrete interface to code following the loader. -/
structure Resident (B : Basis m n) (t : Fin m → ℚ) (u : LinftySVP.Algorithm.Memory) : Prop where
  status : u 9 = 1
  count : u 11 = ↑(fieldCount m n)
  next : u 7 = ↑(targetBase m n + 2 * m)
  height : u 30 = ↑m
  rank : u 31 = ↑n
  matrix : WordsAt u 32 (qm B)
  vector : WordsAt u (targetBase m n) (fractions (List.ofFn t))
  saved : Relocate.Saved (cvpBits B t) u

variable {B : Basis m n} {t : Fin m → ℚ}

theorem Resident.basis_pair (r : Resident B t u) (i : Fin m) (j : Fin n) :
    PairAt u (32 + 2 * (i.val * n + j.val)) (B i j) :=
  matrix_pair B (by rw [matrix_words]; exact r.matrix) i j

theorem Resident.target_pair (r : Resident B t u) (i : Fin m) :
    PairAt u (targetBase m n + 2 * i.val) (t i) :=
  vector_pair t r.vector i

/-- The protected input begins after the whole table, including the two headers. -/
theorem table_fits (B : Basis m n) (t : Fin m → ℚ) :
    targetBase m n + 2 * m ≤ Relocate.base (cvpBits B t).length - 1 := by
  have h := IntegerInput.fit ((fields B t).map Signed.ofInt) []
  rw [List.append_nil, List.length_map, fields_length] at h
  change 30 + fieldCount m n ≤ Relocate.base (cvpBits B t).length - 1 at h
  unfold fieldCount at h
  unfold targetBase
  omega

theorem resident_of_result (res : IntegerInput.Result (cvpBits B t) [] (fields B t) u) :
    Resident B t u := by
  have data : WordsAt u 30 (fields B t) :=
    fun i => res.table i.val _ (List.getElem?_eq_getElem i.isLt)
  change WordsAt u 30 ((m : ℤ) :: (n : ℤ) ::
    (fractions (rows B) ++ fractions (List.ofFn t))) at data
  obtain ⟨height, data⟩ := wordsAt_cons.mp data
  obtain ⟨rank, data⟩ := wordsAt_cons.mp data
  obtain ⟨matrix, vector⟩ := split_words data
  rw [fractions_length, basis_rows_length] at vector
  rw [matrix_words] at matrix
  refine ⟨res.status, ?_, ?_, height, rank, matrix, vector, res.saved⟩
  · rw [res.count, fields_length]
  · rw [res.next, fields_length, show 30 + fieldCount m n = targetBase m n + 2 * m by
      unfold fieldCount targetBase; omega]

end CVPRelease.Input

#print axioms CVPRelease.Input.resident_of_result
#print axioms CVPRelease.Input.Resident.basis_pair
#print axioms CVPRelease.Input.Resident.target_pair
