import CVP.SmallRankGS
import CVPBase.Lattice.LLL
import ExactCVP.ReleaseWire
import Mathlib
import ExactCVP.ReleaseTinyReply

/-!
# Exact small-rank fallback for rational rectangular CVP

Use `solve B t` on the original data. Its only success premise is full
column rank. `solveSame B C t` accepts another presentation of the lattice
and checks the two inclusions, independence and adjacent lengths. For a
known integer matrix, `Request.eval` and `solve_changed` avoid recovery.

The visit count measures enumeration calls, including the root and leaves.
LLL exchanges have a separate input-dependent bound. Neither result charges
for arithmetic, materialization, or a physical RAM caller.
-/

namespace CVPRelease.Tiny

open Spec CVPBase
open CVP.SmallRank (Adjacent triangular localRadius solveWith)

variable {m n : ℕ} {B C : Basis m n} {U : Change n} (t : Fin m → ℚ)

/-- Correctness with a supplied change, without size reduction or Lovász hypotheses. -/
theorem changed_solution (hb : LinearIndependent ℚ B.col) (same : columnLattice C = columnLattice B)
    (coord : C = B * U.map (Int.castRingHom ℚ)) (adj : Adjacent C) :
    ∃ (hc : LinearIndependent ℚ C.col) (a : Coeff n),
      solveWith (triangular C t hc adj) C t localRadius = some a ∧ Nearest B t (push U a) := by
  have hu := change_det hb same coord
  have hc := change_independent hb coord hu
  exact ⟨hc, (transported_solution t hc adj coord hu).2.2⟩

/-- Search data visible at the request boundary, including the exact
cardinality in the original coordinates and coverage of every tie. -/
structure SearchSpec (B : Basis m n) (q : Request m n) (r : Search n) : Prop where
  executed : q.search = some r
  rawLength : r.leaves.length = leafCount n
  original : q.candidates = r.leaves.map (push q.change)
  distinct : q.candidates.Nodup
  cardinality : q.candidates.toFinset.card = ∏ j ∈ Finset.range n, (2 * 2^(j/2) + 1)
  covers : ∀ z, Nearest B t z → z ∈ q.candidates
  inverseCovers : ∀ z, Nearest B t z → push (recover q.basis B) z ∈ r.leaves
  branching : ∀ i : Fin n, (List.range (branches i.val)).length ≤ 2 * 2^((n-1)/2) + 1
  nodes : r.visits = nodeCount n
  bound : 2 * r.visits + 1 ≤ 3 * leafCount n
  uniform : 2 * r.visits + 1 ≤ 3 * (2 * 2^((n-1)/2) + 1)^n
  selected : ∃ z, q.eval = some z ∧ z ∈ q.candidates ∧ Nearest B t z

theorem changed_search (hb : LinearIndependent ℚ B.col)
    (same : columnLattice C = columnLattice B)
    (coord : C = B * U.map (Int.castRingHom ℚ)) (adj : Adjacent C) :
    ∃ r, SearchSpec t B (Request.mk C t U) r := by
  have hu := change_det hb same coord
  have hc := change_independent hb coord hu
  let q := Request.mk C t U
  have hs := q.search_eq hc adj
  obtain ⟨len, _, visits, bound⟩ := q.counts hs
  obtain ⟨nd, card⟩ := q.cardinality hc adj hu
  obtain ⟨_, cover, z, hz, near⟩ := q.solution hc adj coord hu
  refine ⟨_, hs, len, ?_, nd, card.trans (leafCount_eq n), cover, ?_, ?_, visits, bound,
    bound.trans (Nat.mul_le_mul_left 3 (leafCount_le n)), z, hz, cover z near, near⟩
  · change q.candidates = _
    rw [Request.candidates, hs]
  · intro z hz
    have hm := cover z hz
    rw [Request.candidates, hs] at hm
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
    change push U a = z at he
    change push (recover C B) z ∈ _
    rw [recover_inverse hb coord hu, ← he, inverse_push hu]
    exact ha
  · intro i
    rw [List.length_range]
    exact branches_bound i.isLt

/-- The exchange bound uses the width in the actual input encoding. -/
theorem exchanges_lt {s : LLLState m n} (hs : lll B = some s) :
    s.swaps < 3 * (((2 * (cvpBits B t).length + 1) * (m * n + 1)) * n * n + 1) := by
  have h := Wire.cvpBits_bounds B t
  exact lll_swaps_lt_of_size B hs _ (fun i j => (h.matrix i j).1) (fun i j => (h.matrix i j).2)

/-- Every successful request is certified using the state LLL actually returned. -/
theorem request_spec {q : Request m n} (hq : request B t = some q) :
    ∃ (s : LLLState m n) (r : Search n), lll B = some s ∧ s.Reduced B ∧
      q = ⟨s.basis,t,s.change⟩ ∧ |s.change.det| = 1 ∧
      recover s.basis B = s.change⁻¹ ∧ SearchSpec t B q r := by
  rw [request, reduce_eq] at hq
  obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp hq
  obtain ⟨hb,h,hu,_⟩ := lll_spec B hs
  obtain ⟨r,hr⟩ := changed_search t hb h.same h.coordinates h.adjacent
  exact ⟨s,r,hs,h,rfl,hu,(lll_inverse hs).2.1,hr⟩

/-- End-to-end success, distinguishing the original coordinates from
the actual enumerated tuple, with a rank-only search bound. -/
theorem fallback (hb : LinearIndependent ℚ B.col) :
    ∃ (s : LLLState m n) (r : Search n) (a : Coeff n),
      lll B = some s ∧ s.Reduced B ∧ s.swaps < lllFuel B ∧
      request B t = some ⟨s.basis,t,s.change⟩ ∧
      SearchSpec t B ⟨s.basis,t,s.change⟩ r ∧
      pick s.basis t r.leaves = some a ∧
      solve B t = some (push s.change a) ∧ Nearest B t (push s.change a) := by
  obtain ⟨s,hs,h,_,hf⟩ := lll_success B hb
  obtain ⟨r,hr⟩ := changed_search t hb h.same h.coordinates h.adjacent
  have hq : request B t = some ⟨s.basis,t,s.change⟩ := by rw [request, reduce_eq, hs]; rfl
  obtain ⟨z,hz,_,near⟩ := hr.selected
  rw [Request.eval, hr.executed] at hz
  change (pick s.basis t r.leaves).bind (fun a => some (push s.change a)) = some z at hz
  obtain ⟨a,ha,e⟩ := Option.bind_eq_some_iff.mp hz
  have eq : z = push s.change a := (Option.some.inj e).symm
  subst z
  refine ⟨s,r,a,hs,h,hf,hq,hr,ha,?_,near⟩
  rw [solve, hq, Option.bind_some, Request.eval, hr.executed]
  change (pick s.basis t r.leaves).bind _ = _
  rw [ha]
  rfl

#print axioms reduce
#print axioms request
#print axioms reply
#print axioms solve
#print axioms solveSame
#print axioms recover
#print axioms solve_correct
#print axioms solve_changed
#print axioms solveSame_correct
#print axioms solve_zero
#print axioms changed_search
#print axioms request_spec
#print axioms exchanges_lt
#print axioms fallback

end CVPRelease.Tiny

