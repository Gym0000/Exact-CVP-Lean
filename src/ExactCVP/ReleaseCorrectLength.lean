import ExactCVP.ReleaseCleanList
import ExactCVP.ReleaseTotalWidth
import ExactCVP.ReleaseCorrection

/-!
# All supported corrected rows, including unsuccessful preprocessing

The predicate here refers to every candidate's coefficient fields.
It does not assume closeness, progress, or a coverage certificate.
-/
namespace CVPRelease.CorrectLength
open Spec CVP CleanList
open LinftySVP.Algorithm (bits bits_add_bound bits_sub_bound)
open CVPBase.Distance

variable {m n d a u v w b : ℕ} (A : Basis m n) (t : Fin m → ℚ) {x y : Coeff n}
    {us xs : List (Coeff n)}

def Bounded (u : ℕ) (xs : List (Coeff n)) : Prop :=
  ∀ x ∈ xs, ForestBound.Fits u x

theorem wider (h : ForestBound.Fits u x) (le : u ≤ v) : ForestBound.Fits v x :=
  ForestBound.fits_iff_size.mpr fun i => (h.size i).trans le

theorem one (hx : ForestBound.Fits u x) (hy : ForestBound.Fits u y) :
    ForestBound.Fits (u+2) (FixedMoves.move x y) := by
  apply ForestBound.fits_iff_size.mpr
  intro j
  have hd : bits (2*y j) ≤ u+1 := by
    rw [two_mul]
    exact bits_add_bound _ _ (hy.size j) (hy.size j)
  exact bits_sub_bound _ _ ((hx.size j).trans (Nat.le_succ _)) hd

theorem lookup (h : Bounded u us) (i : ℕ) :
    ForestBound.Fits u (Tiny.lookup (fun _ => 0) i ((fun _ => 0) :: us)) := by
  have zero : ForestBound.Fits u (fun _ : Fin n => 0) :=
    fun _ => Nat.two_pow_pos _
  rw [Tiny.lookup_eq]
  cases e : ((fun _ => 0) :: us)[i]? with
  | none => exact zero
  | some z =>
    rcases List.mem_cons.mp (List.mem_of_getElem? e) with rfl | mem
    · exact zero
    · exact h z mem

theorem all_passes (fuel : ℕ) (h : Bounded u us) (hx : ForestBound.Fits u x) :
    (correct A t us fuel x).2 ≤ fuel ∧
      ∀ z, (correct A t us fuel x).1 = some z → ForestBound.Fits (u + 2*fuel) z := by
  induction fuel generalizing u x with
  | zero => simp [correct]
  | succ k ih =>
    rw [correct]
    dsimp only
    split
    · refine ⟨by simp,fun z he => ?_⟩
      obtain rfl := Option.some.inj he
      exact wider hx (by omega)
    · have hu : Bounded (u+2) us := fun a ha => wider (h a ha) (by omega)
      have pass := ih hu (one hx (lookup h (passIndex A t us x)))
      exact ⟨Nat.succ_le_succ pass.1,fun z he => wider (pass.2 z he) (by omega)⟩

theorem survivors_fits (fuel : ℕ) (h : Bounded v us) (hx : Bounded u xs) :
    Bounded (max u v+2*fuel) (survivors A t us xs fuel) := by
  intro y hy
  obtain ⟨z,hz,he⟩ := List.mem_filterMap.mp hy
  have hu : Bounded (max u v) us := fun x m => wider (h x m) (le_max_right ..)
  exact (all_passes A t fuel hu (wider (hx z hz) (le_max_left ..))).2 y he

theorem scans (fuel : ℕ) (xs : List (Coeff n)) (us : List (Coeff n)) :
    (xs.map fun x => (correct A t us fuel x).2).sum ≤ xs.length*fuel := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have bound : (correct A t us fuel x).2 ≤ fuel := by
      obtain ⟨j,le,_,eq⟩ := correct_spec A t us x fuel
      rcases eq with ⟨_,eq⟩|⟨lt,_,eq⟩
      · rw [eq]
      · rw [eq]; exact lt
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,Nat.add_comm]
    exact Nat.add_le_add ih bound

theorem sub (margin : ℚ) (a d : ℕ) (xs : List (Coeff n)) :
    checked a d (trim A t margin (gather A t xs)) ⊆ xs := by
  rw [checked,gather_eq]
  split
  · exact fun z hz => NearTable.representatives_subset A t ((mem_trim A t _ _ z).mp hz).1
  · exact List.nil_subset _

theorem program (q margin : ℚ) (d a : ℕ) (h : Bounded v us) (hx : Bounded u xs) :
    Bounded (max u v+2*cap A d q) (programByIds A t q margin d a us xs) :=
  fun z hz => survivors_fits A t _ h hx z (sub A t margin a d _ hz)

def fuel (m n w d : ℕ) := 3 + d.size + w + 2*(1+m*(1+(1+n*w))) + 1

theorem cap_le {q : ℚ} (ha : ∀ i j, Spine.Fits w (A i j)) (hq : Spine.Fits w q) (d : ℕ) :
    cap A d q ≤ fuel m n w d := by
  have row (i : Fin m) : (∑ j, (A i j).den.size) ≤ n*w := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ => w)
      (fun j _ => (ha i j).size.2)
  have hd : (denominator A 0).size ≤ 1+m*(1+(1+n*w)) := by
    apply (denominator_size A 0).trans
    apply Nat.add_le_add_left
    simpa using Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ => 1+(1+n*w))
      (fun i _ => Nat.add_le_add (le_refl 1) (Nat.add_le_add_left (row i) 1))
  simp only [cap, ScalarBounds.bits_eq_size, SquareQuery.common_eq, fuel]
  have := hq.size.1
  omega

end CVPRelease.CorrectLength
