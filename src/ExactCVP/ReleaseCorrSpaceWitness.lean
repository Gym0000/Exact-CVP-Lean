import ExactCVP.ReleaseCorrSpaceAccess

/-! # Entry witnesses for arbitrary data and pre-existing memory

These are existence proofs for tests. The RAM code consumes an existing
input image and never executes a separate packing procedure.
-/

namespace CVPRelease.CorrSpace

open LinftySVP.Algorithm (Memory Program State)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Edge (RowAt)

variable {m n K R first pc : ℕ} {p : Plan} {P : Program}

/-- Realize a finite list in any old memory, changing only its interval. -/
theorem supply_words (old : Memory) (start : ℕ) (xs : List ℤ) :
    ∃ u, WordsAt u start xs ∧ SameOutside (rg start xs.length) old u := by
  induction xs generalizing start with
  | nil => exact ⟨old, wordsAt_nil _ _, SameOutside.refl _ _⟩
  | cons x xs ih =>
    obtain ⟨v, tail, frame⟩ := ih (start+1)
    refine ⟨v.update start x, wordsAt_cons.mpr ⟨by simp, ?_⟩, ?_⟩
    · intro i
      rw [Finsupp.update_apply, ite_eq_right (by omega)]
      exact tail i
    · intro i hi
      rw [mem_rg, List.length_cons] at hi
      rw [Finsupp.update_apply, ite_eq_right (by omega), frame _ (by rw [mem_rg]; omega)]

theorem supply_args (old : Memory) (p : Plan) (m n K R : ℕ) :
    ∃ u, Args p m n K R u ∧ SameOutside (rg 120 10) old u := by
  obtain ⟨u, regs, frame⟩ := supply_words old 120 (argWords p m n K R)
  exact ⟨u, args_iff.mpr regs, frame⟩

private theorem supply_row (old : Memory) (start : ℕ) (x : Fin n → ℤ) :
    ∃ u, RowAt u start x ∧ SameOutside (rg start n) old u := by
  obtain ⟨u, data, frame⟩ := supply_words old start (List.ofFn x)
  rw [List.length_ofFn] at frame
  exact ⟨u, Edge.rowAt_iff_words.mpr data, frame⟩

/-- One convenient choice for tests with unrelated arrays, including
empty arrays and zero-dimensional rows. -/
def dense (first cap m n K R : ℕ) : Plan :=
  ⟨first, first+m*n, first+m*n+m, cap, first+m*n+m+K*n, first+m*n+m+K*n+R*n⟩

theorem dense_bounds (high : 258 ≤ first) (cap m n K R : ℕ) :
    Bounds (dense first cap m n K R) m n K R := by
  constructor <;> simp only [dense] <;> omega

/-- Realizability for any original rational instance, moves and roots.
Every word outside the sources and raw arguments may be chosen freely. -/
theorem exists_entry (high : 258 ≤ first) (cap : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (us roots : List (Coeff n)) (old : Memory) :
    let q := dense first cap m n us.length roots.length
    ∃ u, Entry q B t us roots u ∧ ∀ i, (i < 120 ∨ 130 ≤ i) →
      (i < first ∨ q.free ≤ i) → u i = old i := by
  intro q
  have b := dense_bounds high cap m n us.length roots.length
  have hx : q.matrix = first := rfl
  have ht : q.target = q.matrix + m*n := rfl
  have hu : q.moves = q.target + m := rfl
  have hr : q.roots = q.moves + us.length*n := rfl
  have hf : q.free = q.roots + roots.length*n := rfl
  obtain ⟨a, regs, fa⟩ := supply_args old q m n us.length roots.length
  obtain ⟨c, mat, fc⟩ := supply_row a q.matrix (flatX B t)
  obtain ⟨d, tar, fd⟩ := supply_row c q.target (ScoreRAM.clearedV B t)
  obtain ⟨e, mov, fe⟩ := supply_row d q.moves (flatMoves us)
  obtain ⟨z, row, fz⟩ := supply_row e q.roots (flatMoves roots)
  refine ⟨z, ⟨regs.keep ?_, b, Edge.tableAt_iff_flat.mpr ?_, ?_, rows_flat.mpr ?_,
    rows_flat.mpr row⟩, ?_⟩
  · intro i lo hi
    rw [fz _ (by rw [mem_rg]; omega), fe _ (by rw [mem_rg]; omega),
      fd _ (by rw [mem_rg]; omega), fc _ (by rw [mem_rg]; omega)]
  · have md := row_before mat (by omega) ht.ge (fd.mono Finset.subset_union_right)
    have me := row_before md (by omega) (by omega) (fe.mono Finset.subset_union_right)
    exact row_before me (by omega) (by omega) (fz.mono Finset.subset_union_right)
  · have te := row_before tar (by omega) hu.ge (fe.mono Finset.subset_union_right)
    exact row_before te (by omega) (by omega) (fz.mono Finset.subset_union_right)
  · exact row_before mov (by omega) hr.ge (fz.mono Finset.subset_union_right)
  · intro i lo hi
    rw [fz _ (by rw [mem_rg]; omega), fe _ (by rw [mem_rg]; omega),
      fd _ (by rw [mem_rg]; omega), fc _ (by rw [mem_rg]; omega),
      fa _ (by rw [mem_rg]; omega)]

/-- No upper bound on dirt in the answer, workspace, destinations or tail. -/
theorem dirty_run (place : At P pc (spaceProgram pc)) (high : 258 ≤ first) (cap : ℕ)
    (B : Basis m n) (t : Fin m → ℚ) (us roots : List (Coeff n))
    (old : Memory) (clock peak : ℕ) :
    let q := dense first cap m n us.length roots.length
    ∃ s z : State, s.pc = pc ∧ s.time = clock ∧ s.peak = peak ∧ s.halted = false ∧
      Entry q B t us roots s.mem ∧
      (∀ i, (i < 120 ∨ 130 ≤ i) → (i < first ∨ q.free ≤ i) → s.mem i = old i) ∧
      Execution q B t us roots P s z := by
  intro q
  obtain ⟨u, h, fr⟩ := exists_entry high cap B t us roots old
  let s : State := ⟨pc, u, false, clock, peak⟩
  obtain ⟨z, e⟩ := space_placed (s := s) h rfl place
  exact ⟨s, z, rfl, rfl, rfl, rfl, h, fr, e⟩

#print axioms exists_entry
#print axioms dirty_run

end CVPRelease.CorrSpace
