import ExactCVP.ReleaseTinySearch

/-!
# Checked requests and deterministic evaluation

A request records the columns to search, the target in the original ambient
space and the integer transformation back to the original presentation.
An external change must satisfy the transport equations in the correctness
theorem. Independence and the adjacent condition are checked by the program.
-/

namespace CVPRelease.Tiny

open Spec CVPBase
open CVP.SmallRank (Adjacent triangular enumerateWith localRadius solveWith)

variable {m n : ℕ}

structure Request (m n : ℕ) where
  basis : Basis m n
  target : Fin m → ℚ
  change : Change n

def request (B : Basis m n) (t : Fin m → ℚ) : Option (Request m n) :=
  (reduce B).map fun s => ⟨s.basis, t, s.change⟩

def Request.search (q : Request m n) : Option (Search n) :=
  let g := table q.basis
  if checked g then some (explore q.basis q.target g n (fun _ => 0)) else none

def Request.candidates (q : Request m n) : List (Coeff n) :=
  match q.search with
  | none => []
  | some r => r.leaves.map (push q.change)

/-- The distance is computed before the final change back to input coordinates. -/
def Request.eval (q : Request m n) : Option (Coeff n) := do
  let r ← q.search
  let a ← pick q.basis q.target r.leaves
  return push q.change a

/-- End-to-end fallback. Both the empty presentation and rank-deficient
presentations are handled by the same program. -/
def solve (B : Basis m n) (t : Fin m → ℚ) : Option (Coeff n) :=
  (request B t).bind Request.eval

variable (q : Request m n)

theorem Request.search_eq (hc : LinearIndependent ℚ q.basis.col) (adj : Adjacent q.basis) :
    q.search = some (explore q.basis q.target (table q.basis) n (fun _ => 0)) := by
  rw [Request.search, ite_eq_left ((checked_iff _).mpr ⟨hc,adj⟩)]

theorem Request.candidates_eq (hc : LinearIndependent ℚ q.basis.col) (adj : Adjacent q.basis) :
    q.candidates = (enumerateWith (triangular q.basis q.target hc adj) localRadius n 0).map
      (push q.change) := by
  rw [Request.candidates, q.search_eq hc adj]
  exact congrArg (List.map (push q.change)) (explore_eq _ _ hc adj n _)

theorem Request.eval_eq (hc : LinearIndependent ℚ q.basis.col) (adj : Adjacent q.basis) :
    q.eval = (solveWith (triangular q.basis q.target hc adj) q.basis q.target localRadius).map
      (push q.change) := by
  rw [Request.eval, q.search_eq hc adj]
  change (pick _ _ _).bind (fun a => some (push q.change a)) = _
  rw [pick_explore_eq _ _ hc adj]
  cases solveWith (triangular q.basis q.target hc adj) q.basis q.target localRadius <;> rfl

theorem Request.solution {B : Basis m n} (hc : LinearIndependent ℚ q.basis.col)
    (adj : Adjacent q.basis) (coord : q.basis = B * q.change.map (Int.castRingHom ℚ))
    (hu : |q.change.det| = 1) :
    q.candidates.length = leafCount n ∧
    (∀ z, Nearest B q.target z → z ∈ q.candidates) ∧
    ∃ z, q.eval = some z ∧ Nearest B q.target z := by
  rw [q.eval_eq hc adj, q.candidates_eq hc adj, leafCount_eq]
  obtain ⟨len, cover, a, ha, hmin⟩ := transported_solution q.target hc adj coord hu
  exact ⟨len, cover, push q.change a, by rw [ha]; rfl, hmin⟩

variable {B C : Basis m n} {U : Change n} (t : Fin m → ℚ)

/-- Any supplied change onto the same lattice works as soon as the adjacent
length bound holds. Independence of the changed basis follows automatically. -/
theorem solve_changed (hb : LinearIndependent ℚ B.col) (same : columnLattice C = columnLattice B)
    (coord : C = B * U.map (Int.castRingHom ℚ)) (adj : Adjacent C) :
    ∃ z, (Request.mk C t U).eval = some z ∧ Nearest B t z := by
  have hu := change_det hb same coord
  exact ((Request.mk C t U).solution (change_independent hb coord hu) adj coord hu).2.2

/-- Evaluation agrees exactly with using the computed LLLState directly. -/
theorem solve_eq {s : LLLState m n} (hs : lll B = some s) :
    let h := (lll_spec B hs).2.1
    solve B t =
      (solveWith (triangular s.basis t h.independent h.adjacent) s.basis t localRadius).map
        (push s.change) := by
  have h := (lll_spec B hs).2.1
  rw [solve, request, reduce_eq, hs]
  exact (Request.mk s.basis t s.change).eval_eq h.independent h.adjacent

/-- Full column rank is the only hypothesis on the original input. -/
theorem solve_correct (hb : LinearIndependent ℚ B.col) :
    ∃ z, solve B t = some z ∧ Nearest B t z := by
  obtain ⟨s, hs, h, _, _, a, ha, near⟩ := lll_solution t B hb
  exact ⟨push s.change a, by rw [solve_eq t hs, ha]; rfl, near⟩

theorem solve_none_iff : solve B t = none ↔ ¬LinearIndependent ℚ B.col := by
  constructor
  · intro h hb
    obtain ⟨z,hz,_⟩ := solve_correct t hb
    rw [h] at hz
    contradiction
  · intro h
    rw [solve, request, reduce_eq, (lll_eq_none_iff B).mpr h]
    rfl

theorem solve_spec {z : Coeff n} (h : solve B t = some z) :
    LinearIndependent ℚ B.col ∧ Nearest B t z := by
  have hb : LinearIndependent ℚ B.col := by
    by_contra hn
    rw [(solve_none_iff t).mpr hn] at h
    contradiction
  obtain ⟨y,hy,near⟩ := solve_correct t hb
  rw [h] at hy
  exact ⟨hb, (Option.some.inj hy).symm ▸ near⟩

theorem solve_zero (A : Basis m 0) : solve A t = some 0 := by
  obtain ⟨z,hz,_⟩ := solve_correct (B := A) t linearIndependent_empty_type
  rwa [Subsingleton.elim z 0] at hz

#print axioms request
#print axioms Request.search
#print axioms Request.candidates
#print axioms Request.eval
#print axioms solve
#print axioms solve_correct
#print axioms solve_changed
#print axioms solve_zero

end CVPRelease.Tiny

