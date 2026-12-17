import ExactCVP.ReleaseTransportBoundary

/-!
# Nonvacuous executions in both regimes

The fixtures here are specifications of initial memory only. At every rank
we can realize the two adjacent input arrays on top of arbitrary stale
memory, and use exactly the same host and breakpoint.
-/

namespace CVPRelease.Transport.Boundary

open LinftySVP.Algorithm (Memory State run)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)

variable {n L p d : ℕ}

/-- Model a resident row for the boundary tests, preserving every other cell. -/
private noncomputable def resident (m : Memory) (p : ℕ) (x : Coeff d) : Memory :=
  Finsupp.onFinset (rg p d ∪ m.support)
    (fun i => if h : i ∈ rg p d then x ⟨i-p, by rw [mem_rg] at h; omega⟩ else m i)
    (by
      intro i hn
      by_cases h : i ∈ rg p d
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr (by
          simpa only [dite_eq_right h] using hn)))

private theorem resident_row (m : Memory) (p : ℕ) (x : Coeff d) :
    Edge.RowAt (resident m p x) p x := by
  intro i
  simp [resident, Finsupp.onFinset_apply]

private theorem resident_before (m : Memory) (x : Coeff d) {i : ℕ} (hi : i < p) :
    resident m p x i = m i := by
  have out : i ∉ rg p d := by rw [mem_rg]; omega
  simp only [resident, Finsupp.onFinset_apply, dite_eq_right out]

/-- An actual signed input of width one for all ranks, including ranks in
the main regime. The candidate is the all-negative vector. -/
noncomputable def identityInput (m : Memory) (n L : ℕ) : Memory :=
  let U : Tiny.Change n := 1
  let data := resident m 258 (fun i : Fin (n*n) => U i.divNat i.modNat)
  let vec := resident data (258+n*n) (fun _ : Fin n => -1)
  headers vec n L 258 (258+n*n) (258+n*n+n)

theorem identity_entry (m : Memory) (hn : n ≤ L) :
    Entry L 1 258 (258+n*n) (258+n*n+n) (1 : Tiny.Change n)
      (fun _ => -1) (identityInput m n L) := by
  let U : Tiny.Change n := 1
  let data := resident m 258 (fun i : Fin (n*n) => U i.divNat i.modNat)
  let vec := resident data (258+n*n) (fun _ : Fin n => -1)
  have mat : Edge.TableAt data 258 U := Edge.tableAt_iff_flat.mpr (resident_row _ _ _)
  have cand : Edge.RowAt vec (258+n*n) (fun _ : Fin n => -1) := resident_row _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, hn, le_rfl, Nat.le_add_right .., Nat.le_add_right .., le_rfl,
    ?_, ?_, ?_, ?_⟩
  all_goals try (solve | simp [identityInput, headers, Finsupp.update_apply])
  · intro i j
    have ix := Edge.row_mem 258 i j
    rw [mem_rg] at ix
    unfold identityInput
    rw [outside (le_trans (by decide : 257 ≤ 258) ix.1), resident_before _ _ ix.2]
    exact mat i j
  · intro i
    unfold identityInput
    rw [outside (by omega)]
    exact cand i
  · intro i j
    rw [Matrix.one_apply]
    split <;> decide
  · intro i
    exact (by decide : LinftySVP.Algorithm.bits (-1 : ℤ) ≤ 1)

/-- A closed test predicate that retains the real host observations. -/
def Test (m : Memory) (n L : ℕ) : Prop :=
  let s := caller (identityInput m n L)
  ∃ t : State, run host (ticks n) s = PMF.pure t ∧ t.pc = 57 ∧
    ExitFields.Row L (fieldBound L (258+n*n+n).size)
      ⟨(fun _ : Fin n => (-1 : ℤ)), t, ticks n⟩ ∧
    (∀ i : Fin n, t.mem (258+n*n+n+i.val) = -1) ∧
    t.mem 204 = (pointer L (258+n*n+n) n : ℤ)

theorem any_rank (dirty : Memory) (hn : n ≤ L) : Test dirty n L := by
  let s := caller (identityInput dirty n L)
  obtain ⟨t,r⟩ := placed (s := s) (identity_entry dirty hn) rfl here
  have row := r.row
  have image := r.out.image
  rw [Tiny.push_eq, Matrix.one_mulVec] at row image
  exact ⟨t, r.run_eq, r.pc, row, image, r.out.scratch⟩

/-- Force both outcomes of the public rank test. The large execution is
proved symbolically, without expanding the matrix or running a simulator. -/
theorem both_regimes (dirty : Memory) :
    let c : CVP.Parameters.Schedule := ⟨0, 100000⟩
    Regime.main c 1 = false ∧ Test dirty 1 13 ∧
    Regime.main c (2^128) = true ∧ Test dirty (2^128) (2^128 * 2^128 * 16) := by
  intro c
  exact ⟨by decide, any_rank dirty (by decide), by decide, any_rank dirty (by decide)⟩

#print axioms identity_entry
#print axioms any_rank
#print axioms both_regimes

end CVPRelease.Transport.Boundary
