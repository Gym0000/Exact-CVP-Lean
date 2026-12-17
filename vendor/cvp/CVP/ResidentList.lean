module

public import CVP.ResidentPack
public import CVP.ListBridge
public import CVP.AdvanceSize

/-!
# From actual correction runs to the geometric list specification

Every root occurrence has its own initially packed memory. The runs
include the final halt. Their output tags determine which entries of the
ordered list survive. Filtering by parity and distance here is still
mathematical, and the cost of preparing each image is a separate obligation.
-/

@[expose] public section
namespace CVP.ResidentList
open LinftySVP.Algorithm FixedMoves NearTable ResidentFuel ResidentPack

variable {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
  (us : List (Fin n → ℤ)) (cap : ℕ)

def bound (c : Fin n → ℤ) :=
  let N := (0::us).length
  stepBound m n N cap * rateBound B t 0 (layout m n N) 30 (cp n N) (up m n N) N cap
    (numeratorWidth B t) (coeffWidth c us + 2*cap) + 1

def read (n N : ℕ) (s : State) := result n (cp n N) s.mem

def Ran (c : Fin n → ℤ) (r : State) : Prop :=
  let N := (0::us).length
  let mem := memory B t c us cap
  run host (stepBound m n N cap + 1) (init mem) = PMF.pure r ∧
    r.halted = true ∧ Return B t c us (layout m n N) 30 (cp n N) (up m n N) cap mem r.mem ∧
    r.time ≤ bound B t us cap c ∧ r.peak ≤ space mem + 2*r.time

/-- The sum is over all executed passes for all roots, including failed
corrections. Two equal input occurrences are charged twice. -/
theorem runs (roots : List (Fin n → ℤ)) :
    ∃ rs : List State, List.Forall₂ (Ran B t us cap) roots rs ∧
      (rs.map (fun r => r.time)).sum ≤ (roots.map (bound B t us cap)).sum ∧
      rs.filterMap (read n (0::us).length) = survivors B t us roots cap := by
  induction roots with
  | nil => exact ⟨[],.nil,le_rfl,rfl⟩
  | cons c roots ih =>
    obtain ⟨rs,hr,ht,hs⟩ := ih
    obtain ⟨r,law,halt,out,time,peak⟩ := ResidentPack.complete B t c us cap
    refine ⟨r::rs,.cons ⟨law,halt,out,time,peak⟩ hr,?_,?_⟩
    · rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      exact Nat.add_le_add time ht
    · have he : read n (0::us).length r = (correct B t us cap c).1 := out.outcome
      unfold survivors at hs ⊢
      rw [List.filterMap_cons,List.filterMap_cons,he,hs]

noncomputable section
open Candidates MoveGeometry Parameters ParityMass GaussianMass ListCard Sumset
open scoped Classical

/-- The geometry is proved for the list read from the states in `runs`.
No assumption about a list of correct answers from the correction routine. -/
theorem search_input {b : ℝ} {d : ℕ} {q δ : ℚ} {roots : List (Fin n → ℤ)}
    (hB : LinearIndependent ℚ B.col) (hq : 0 < q)
    (net : NetDepth.Covered B d q us)
    (hits : ∀ z, Near B t δ z → Cell (lattice B) (3/2) (residual B t z) →
      ∃ u, z + 2 • u ∈ roots ∧ NetMass.Q (Real.sqrt (q:ℝ)) (point B u) ≤ 19*d/3)
    (hδ : 0 ≤ δ) (tol : (Real.pi / Real.log 2) * (δ:ℝ) ≤ d*(q:ℝ))
    (hg : logRatio (groupOf B) (Real.sqrt (q:ℝ)) ≤ 17*d)
    (hp : ratio (groupOf B) (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^b) :
    let k := NetDepth.steps B d q + 1
    ∃ rs : List State, List.Forall₂ (Ran B t us k) roots rs ∧
      (rs.map (fun r => r.time)).sum ≤ (roots.map (bound B t us k)).sum ∧
      let S := trim B t δ (representatives B t (rs.filterMap (read n (0::us).length)))
      let U := residuals B t S
      U.card = S.length ∧ U.card ≤ 2^(⌈b⌉₊+18*d) ∧ U.Nonempty ∧
        ParityTable (groupOf B) (origin t) U ∧ ContainsNear (groupOf B) (origin t) δ U ∧
        ∀ y ∈ U, Cell (lattice B) 3 y := by
  intro k
  obtain ⟨rs,hr,ht,hs⟩ := runs B t us k roots
  refine ⟨rs,hr,ht,?_⟩
  rw [hs]
  exact ListCard.search_input hB hq net hits hδ tol hg hp

end
end CVP.ResidentList
