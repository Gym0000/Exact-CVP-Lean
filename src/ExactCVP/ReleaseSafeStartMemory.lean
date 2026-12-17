import ExactCVP.ReleaseSafeStartWrites

/-!
# Exact high memory at arbitrary observation times

The value of an individual cell is zero before its unique store, then
the original signed integer thereafter. The remaining high bank starts
immediately at the first field whose store has yet to execute.
-/

namespace CVPRelease.SafeStart

open LinftySVP.Algorithm (Program State Memory Instr bits addressBits run loadBits init execute
  WellFormed space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (WordsAt PrefixIn rg)
open RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (step_outside)

variable {m n k i : ℕ} {P : Program} {v z : State} {B : Basis m n} {t : Fin m → ℚ}
  {c : Schedule} {yes no : Text}

namespace Public

variable (h : Public P z c B t yes no k)
include h

/-- At every step, this describes the whole high table, including zero
entries and the instants between the indirect load and store. -/
theorem field_at (early : i ≤ k) (hv : v ∈ (execute P (cvpBits B t) i).support)
    (r : Fin (Input.fields B t).length) :
    let L := (cvpBits B t).length
    v.mem (a L+r.val) = if storeTick L (Input.fieldCount m n) r.val < i
      then (Input.fields B t).get r else 0 := by
  intro L
  let d := storeTick L (Input.fieldCount m n) r.val
  let p := a L+r.val
  change v.mem p = if d < i then _ else _
  induction i generalizing v with
  | zero =>
    have eq : v = init (loadBits (cvpBits B t)) := (PMF.mem_support_pure_iff ..).mp hv
    rw [eq, ite_eq_right (Nat.not_lt_zero d)]
    change loadBits (cvpBits B t) p = 0
    apply Finsupp.notMem_support_iff.mp
    intro bad
    have := Finset.mem_range.mp (LinftySVP.Algorithm.loadBits_support_subset _ bad)
    unfold p a L at this
    omega
  | succ i ih =>
    by_cases atStore : i = d
    · obtain ⟨_, _, y, _, _, _, _, _, _, _, store, after, _⟩ := h.store_at r
      subst i
      rw [after, PMF.mem_support_pure_iff] at hv
      rw [hv, ite_eq_left (Nat.lt_succ_self d)]
      exact store.read
    change v ∈ (run P (i+1) (init (loadBits (cvpBits B t)))).support at hv
    rw [LinftySVP.Algorithm.run_add] at hv
    obtain ⟨u, hu, last⟩ := (PMF.mem_support_bind_iff _ _ _).mp hv
    rw [LinftySVP.Algorithm.run_one] at last
    have same : v.mem p = u.mem p := by
      apply step_outside P u v p _ last
      intro live op fetch hit
      have written : WritesAt P (cvpBits B t) i p := ⟨u, hu, live, op, fetch, hit⟩
      have time := ((h.high_write_iff (p := p) (Nat.le_add_right ..)).mp
        ⟨early, written⟩).2
      unfold p L at time
      rw [Nat.add_sub_cancel_left] at time
      exact atStore time
    rw [same, ih (by omega) hu]
    split_ifs <;> first | rfl | omega

/-- After the first r stores, no cell at or above the next destination has
been touched. This includes the bottom test of the previous iteration. -/
theorem clean_frontier (early : i ≤ k) (hv : v ∈ (execute P (cvpBits B t) i).support)
    (r : ℕ) (limit : i ≤ storeTick (cvpBits B t).length (Input.fieldCount m n) r) :
    Guest.Clean (a (cvpBits B t).length + r) v.mem := by
  intro p hp
  by_cases far : free (cvpBits B t).length m n ≤ p
  · exact h.clean_at early hv p far
  let l := p - a (cvpBits B t).length
  have index : l < (Input.fields B t).length := by
    rw [Input.fields_length]
    unfold l
    unfold free F₀ at far
    omega
  have order : i ≤ storeTick (cvpBits B t).length (Input.fieldCount m n) l := by
    unfold storeTick moveTicks at limit ⊢
    unfold l
    omega
  have eq := h.field_at early hv ⟨l, index⟩
  simp only [ite_eq_right (Nat.not_lt_of_ge order)] at eq
  rwa [show a (cvpBits B t).length + l = p from Nat.add_sub_of_le (by omega)] at eq

end Public

end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.Public.field_at
#print axioms CVPRelease.SafeStart.Public.clean_frontier
