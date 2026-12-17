import ExactCVP.ReleaseBacksolveReduction
import ExactCVP.ReleaseBackGrowth

/-! # Exact mixed-radix enumeration from the same reverse loop -/
namespace CVPRelease.Backsolve
open Spec (Basis Coeff)
open CVPBase
open Tiny (leafCount branches window)
open LinftySVP.Algorithm (bits bits_sub_bound)

variable {m n k : ℕ} {C : Table n} {b : Vec n} {A : Basis m n} {t : Fin m → ℚ}

/-- One small signed offset at each row, computed from the leaf ordinal. -/
def digits (n a : ℕ) : Vec n := fun i =>
  ((a % leafCount (i.val+1) / leafCount i.val : ℕ):ℤ) - window i.val

theorem digit_fits (n a : ℕ) : Edge.Fits (n+3) (digits n a) := by
  intro i
  have small := Nat.mod_lt a (MixedRadix.count_pos (i.val+1))
  have first := MixedRadix.digit_size (MixedRadix.split_code small).1
  have second := MixedRadix.window_size i.val
  exact bits_sub_bound _ _ (L:=n+2) (first.trans (by omega)) (second.le.trans (by omega))

theorem rounded (h : Target C b A t) (i : Fin n)
    (z : Vec n) (zero : ∀ j ≤ i, z j = 0) :
    nearest (b i - GramCore.dot (C i) z) (C i i) =
      Tiny.roundQ (Tiny.center A t (Tiny.table A) i z) := by
  rw [nearest_eq _ (h.data.pos i),Int.cast_sub,sub_div,h.rhs,ratio_dot h.data,
    Tiny.roundQ_eq,MixedRadix.center_affine,Tiny.coordQ_eq]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [MixedRadix.row]
  split
  · rw [Tiny.coordQ_eq]; rfl
  · next hj => simp [zero j (le_of_not_gt hj)]

theorem leaf_loop (h : Target C b A t) (a : ℕ) (hk : k ≤ n)
    (z : Vec n) (zero : ∀ i : Fin n, i.val < k → z i = 0) :
    loop C b (digits n a) k z =
      MixedRadix.descend A t (Tiny.table A) k z (a % leafCount k) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    have eq : write C b (digits n a) i z =
        MixedRadix.write A t (Tiny.table A) i z (a % leafCount (k+1) / leafCount k) := by
      rw [write_eq, MixedRadix.write,term,rounded h _ _ (fun j hj =>
        zero j (Nat.lt_succ_of_le (show j.val ≤ k from hj))),digits,← add_sub_assoc]
    have earlier (j : Fin n) (hj : j.val < k) : write C b (digits n a) i z j = 0 := by
      have ne : j ≠ i := fun e => hj.ne (congrArg Fin.val e)
      rw [write,ite_eq_right ne,zero j (by omega)]
    rw [loop_step _ _ _ (show k < n from hk),ih (by omega) _ earlier,eq,
      MixedRadix.descend,dite_eq_left (show k < n from hk)]
    dsimp only
    rw [Nat.mod_mod_of_dvd _ (show leafCount k ∣ leafCount (k+1) from dvd_mul_left ..)]

/-- No adjacency or success event enters this equality. -/
theorem leaf (h : Target C b A t) {a : ℕ} (ha : a < leafCount n) :
    solve C b (digits n a) n = MixedRadix.decode A t (Tiny.table A) a := by
  rw [solve,leaf_loop h _ le_rfl _ (fun _ _ => rfl),Nat.mod_eq_of_lt ha]
  rfl

theorem enumeration (h : Target C b A t) :
    (List.range (leafCount n)).map (fun a => solve C b (digits n a) n) =
      (Tiny.explore A t (Tiny.table A) n (fun _ => 0)).leaves := by
  rw [← MixedRadix.leaves_eq,MixedRadix.leaves]
  exact List.map_congr_left (fun a ha => leaf h (List.mem_range.mp ha))

#print axioms digits
#print axioms rounded
#print axioms leaf
#print axioms enumeration
end CVPRelease.Backsolve
