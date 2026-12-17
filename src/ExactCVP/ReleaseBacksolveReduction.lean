import ExactCVP.ReleaseBacksolve
import ExactCVP.ReleaseMixedRadix
import ExactCVP.ReleaseLevelReuse

/-! # The same integer Gram cache computes every size-reduction column -/
namespace CVPRelease.Backsolve
open CVPBase
open Spec (Basis Coeff)
open scoped Matrix

variable {m n k : ℕ} {A : Basis m n} {C : Table n} {b : Vec n}

structure MatrixCache (C : Table n) (A : Basis m n) : Prop where
  pos : ∀ i, 0 < C i i
  ratio : ∀ i j, (C i j : ℚ) / C i i = gsCoeff A i j

structure Target (C : Table n) (b : Vec n) (A : Basis m n) (t : Fin m → ℚ) : Prop where
  data : MatrixCache C A
  rhs : ∀ i, (b i : ℚ) / C i i = gsCoordinate A i t

theorem initial {t : Fin m → ℚ} (full : LinearIndependent ℚ A.col) :
    Target (LevelReuse.prepare A t).entries (LevelReuse.prepare A t).target A t := by
  have h := LevelReuse.raw t full
  exact ⟨⟨fun i => (h i).2.2.1,fun i => (h i).2.2.2.2.2⟩,
    fun i => (h i).2.2.2.2.1⟩

theorem nearest_eq (z : ℤ) {d : ℤ} (pos : 0 < d) :
    nearest z d = round ((z:ℚ)/d) := by
  have cast : (d.toNat:ℤ) = d := Int.toNat_of_nonneg pos.le
  have rat : (d.toNat:ℚ) = d := by exact_mod_cast cast
  have h := MixedRadix.roundRatio_eq z (D := d.toNat) (by omega)
  rw [MixedRadix.roundRatio,Nat.cast_mul,Nat.cast_ofNat,cast,rat] at h
  exact h

theorem ratio_dot (h : MatrixCache C A) (i : Fin n) (v : Vec n) :
    (GramCore.dot (C i) v : ℚ) / C i i = ∑ j, (v j : ℚ) * gsCoeff A i j := by
  rw [GramCore.dot_eq,Int.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul,mul_comm,mul_div_assoc,h.ratio]

theorem step_value (h : MatrixCache C A) (j i : Fin n) (v : Vec n) :
    term C (fun t => C t j) (fun _ => 0) i v =
      round (gsCoeff A i j - ∑ a, (v a : ℚ) * gsCoeff A i a) := by
  rw [term,add_zero,nearest_eq _ (h.pos i),Int.cast_sub,sub_div,h.ratio,ratio_dot h]

/-- The working vector holds the corrections already committed. The final subtraction produces
the signed change of coordinates. This distinction matters at a half tie. -/
theorem reduce (h : MatrixCache C A) (j : Fin n) (hk : k ≤ n) (v : Vec n)
    (x : Fin m → ℚ) (zero : ∀ i : Fin n, i.val < k → v i = 0)
    (coord : ∀ i, gsCoordinate A i x = gsCoeff A i j - ∑ a, (v a : ℚ) * gsCoeff A i a) :
    loop C (fun t => C t j) (fun _ => 0) k v = v + (reduceByPrefix A k hk x).2 := by
  induction k generalizing v x with
  | zero => rw [loop,reduceByPrefix,add_zero]
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    let a := round (gsCoordinate A i x)
    let next : Vec n := v + Pi.single i a
    have equal : write C (fun t => C t j) (fun _ => 0) i v = next := by
      funext u
      by_cases e : u = i
      · subst u
        rw [write,ite_eq_left rfl,step_value h,← coord]
        exact (show next i = a by simp [next,zero i (Nat.lt_succ_self k)]).symm
      · simp [next,write,e]
    have nz (u : Fin n) (hu : u.val < k) : next u = 0 := by
      have diff : u ≠ i := fun e => hu.ne (congrArg Fin.val e)
      simp [next,diff,zero u (by omega)]
    have update (t : Fin n) :
        gsCoordinate A t (x - a • A.col i) = gsCoeff A t j -
          ∑ u, (next u : ℚ) * gsCoeff A t u := by
      rw [gsCoordinate_sub_column,coord]
      simp only [next,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib]
      have one : (∑ u, (((Pi.single i a : Vec n) u):ℚ) * gsCoeff A t u) =
          (a:ℚ) * gsCoeff A t i := by
        rw [Finset.sum_eq_single i]
        · rw [Pi.single_eq_same]
        · intro u _ ne; rw [Pi.single_eq_of_ne ne,Int.cast_zero,zero_mul]
        · simp
      rw [one,sub_add_eq_sub_sub]
    rw [loop_step _ _ _ (show k < n from hk),equal,ih (Nat.le_of_lt hk) next _ nz update,
      reduceByPrefix]
    simp only [next,i,a,add_assoc,add_comm (Pi.single _ _ : Coeff n)]

def correction (C : Table n) (j : Fin n) := solve C (fun i => C i j) (fun _ => 0) j.val

def change (C : Table n) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (if i = j then 1 else 0) - correction C j i

theorem correction_eq (h : MatrixCache C A) (j : Fin n) :
    correction C j = (reduceByPrefix A j.val j.isLt.le (A.col j)).2 := by
  have r := reduce h j j.isLt.le 0 (A.col j) (fun _ _ => rfl) (by intros; simp [gsCoeff])
  rw [zero_add] at r
  exact r

theorem change_eq (h : MatrixCache C A) : change C = (lllReducePass A).2 := by
  ext i j
  change (if i=j then (1:ℤ) else 0) - correction C j i =
    (if i=j then (1:ℤ) else 0) - (sizeReduceData A)[j].2[i]
  rw [correction_eq h,sizeReduceData_coeff]

theorem size_eq (h : MatrixCache C A) :
    sizeReduce A = A * (change C).map (Int.castRingHom ℚ) := by
  rw [change_eq h,← lllReducePass_basis,lllReducePass_change]

#print axioms correction
#print axioms change
#print axioms change_eq
#print axioms size_eq
end CVPRelease.Backsolve
