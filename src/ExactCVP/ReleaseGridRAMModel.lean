import ExactCVP.ReleaseGridSolve
import ExactCVP.ReleaseSetup
import ExactCVP.ReleaseDenomRAM

/-! # Original matrix words and the closed grid recurrence -/

namespace CVPRelease.GridRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)

variable {m n g i : ℕ}

/-- Only the canonical matrix pairs, with no target or padding. -/
def fields (A : Basis m n) := Spec.fractions (Spec.rows A)

theorem fields_length (A : Basis m n) : (fields A).length = 2*(m*n) := by
  rw [fields, Input.fractions_length, Input.basis_rows_length]

/-- Maximum magnitude width of a list of signed machine words. -/
noncomputable def widest (xs : List ℤ) :=
  xs.foldr (fun z a => max (bits z) a) 0

theorem widest_le {xs : List ℤ} : widest xs ≤ g ↔ ∀ z ∈ xs, bits z ≤ g := by
  induction xs with
  | nil => simp [widest]
  | cons z xs ih =>
    change max (bits z) (widest xs) ≤ g ↔ _
    rw [max_le_iff, ih, List.forall_mem_cons]

theorem widest_step (xs : List ℤ) (hi : i < xs.length) :
    widest (xs.drop i) = max (widest (xs.drop (i+1))) (bits xs[i]) := by
  rw [List.drop_eq_getElem_cons hi, max_comm]
  rfl

private theorem maxOf_le {d : ℕ} {f : Fin d → ℕ} :
    Grid.maxOf f ≤ g ↔ ∀ j, f j ≤ g := by
  refine ⟨fun h j => (Grid.le_maxOf f j).trans h, fun h => ?_⟩
  have aux (xs : List ℕ) (hx : ∀ x ∈ xs, x ≤ g) : xs.foldr Nat.max 0 ≤ g := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      rw [List.foldr_cons]
      exact max_le (hx x (by simp)) (ih fun y hy => hx y (List.mem_cons_of_mem x hy))
  apply aux
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  exact h j

/-- A zero numerator costs zero halving rounds. Its canonical denominator
has at least one bit, so the one-bit convention leaves the maximum unchanged. -/
theorem pair_bits (q : ℚ) :
    max (bits q.num) (bits (q.den : ℤ)) =
      Nat.max (q.num.natAbs.log2 + 1) (q.den.log2 + 1) := by
  have pos (k : ℕ) (h : 0 < k) : k.size = k.log2 + 1 :=
    Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self)
      (Nat.lt_size.mpr (Nat.log2_self_le h.ne'))
  change max q.num.natAbs.size q.den.size = _
  rw [pos _ q.den_pos]
  by_cases h : q.num.natAbs = 0
  · rw [h, show Nat.log2 0 = 0 from rfl, Nat.size_zero]
    change max 0 (q.den.log2 + 1) = max 1 (q.den.log2 + 1)
    omega
  rw [pos _ (Nat.pos_of_ne_zero h)]

private theorem all_ofFn {α : Type} {d : ℕ} (f : Fin d → α) (p : α → Prop) :
    (∀ x ∈ List.ofFn f, p x) ↔ ∀ i, p (f i) := by
  constructor
  · exact fun h i => h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · intro h x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact h i

theorem fields_bits (A : Basis m n) : widest (fields A) = Grid.entryBits A := by
  apply eq_of_forall_ge_iff
  intro b
  rw [widest_le, Grid.entryBits, maxOf_le]
  simp only [maxOf_le, fields, Spec.fractions, Spec.rows, List.forall_mem_flatMap,
    List.forall_mem_flatten, all_ofFn, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true, ← pair_bits, max_le_iff]

/-- Number of transitions. The output has one more pair. -/
def last (m n g : ℕ) := Grid.steps n (Grid.matrixHeight m n g)

def count (m n g : ℕ) := last m n g + 1

def exponent (m n g : ℕ) := Grid.denomBits m n g + n

/-- Mathematical contents of a pair of working registers. -/
def term (m n g i : ℕ) :=
  Grid.square (Grid.width (Grid.seed n (Grid.denomBits m n g)) n i)

def ratio (n : ℕ) := Grid.square (Grid.factor n)

theorem ratio_eq (n : ℕ) :
    ratio n = ((2*n+1)*(2*n+1), max 1 (2*n) * max 1 (2*n)) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [max_eq_right (by omega : 1 ≤ 2*(n+1))]
    simp [ratio, Grid.square, Grid.factor]

theorem first_eq (m n g : ℕ) :
    term m n g 0 = (1, 2 ^ exponent m n g * 2 ^ exponent m n g) := by
  simp [term, Grid.square, Grid.width, Grid.seed, exponent, Nat.pow_eq]

theorem next_eq (m n g i : ℕ) :
    term m n g (i+1) =
      ((term m n g i).1 * (ratio n).1, (term m n g i).2 * (ratio n).2) := by
  simp only [term, ratio, Grid.square, Grid.width, Nat.pow_eq, pow_succ]
  congr 1 <;> ring

def output (A : Basis m n) := Grid.squares (Grid.matrixGrid A)

theorem output_length (A : Basis m n) : (output A).length = count m n (Grid.entryBits A) := by
  rw [output, Grid.squares_length, Grid.matrixGrid_length]
  rfl

theorem output_at (A : Basis m n) (hi : i < (output A).length) :
    (output A)[i] = term m n (Grid.entryBits A) i := by
  have le : i ≤ last m n (Grid.entryBits A) := Nat.le_of_lt_succ (hi.trans_eq (output_length A))
  unfold output Grid.squares at hi ⊢
  rw [List.getElem_map, Grid.matrixGrid_get A le]
  rfl

theorem term_bits (hi : i ≤ last m n g) :
    (term m n g i).1.size ≤ 2 * Grid.storedBits n (Grid.matrixHeight m n g) ∧
    (term m n g i).2.size ≤ 2 * Grid.storedBits n (Grid.matrixHeight m n g) := by
  apply Grid.square_bits (u := Grid.denomBits m n g) (v := m+g)
  exact List.mem_map.mpr ⟨_, Grid.mem_grid.mpr ⟨i, hi, rfl⟩, rfl⟩

/-- Payload width, with address and relocated program bits accounted for separately. -/
def wordBound (m n g : ℕ) :=
  m + 6*n + g + 2*(m*n) + n*g + Grid.matrixHeight m n g +
    count m n g + 2 * Grid.storedBits n (Grid.matrixHeight m n g) + 10

theorem term_fits (hi : i ≤ last m n g) :
    (term m n g i).1.size ≤ wordBound m n g ∧
    (term m n g i).2.size ≤ wordBound m n g := by
  have := term_bits hi
  unfold wordBound
  omega

theorem ratio_fits (m n g : ℕ) :
    (ratio n).1.size ≤ wordBound m n g ∧ (ratio n).2.size ≤ wordBound m n g := by
  rw [ratio_eq]
  have a := ScalarBounds.size_mul (Setup.size_self (2*n+1)) (Setup.size_self (2*n+1))
  have b := ScalarBounds.size_mul (Setup.size_self (max 1 (2*n))) (Setup.size_self (max 1 (2*n)))
  exact ⟨a.trans (by unfold wordBound; omega), b.trans (by unfold wordBound; omega)⟩

end CVPRelease.GridRAM
