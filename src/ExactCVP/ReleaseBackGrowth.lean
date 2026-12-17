import ExactCVP.ReleaseBacksolve
import ExactCVP.ReleaseScoreRAM

/-! # Linear growth, including all intermediate data in one descending pass -/
namespace CVPRelease.Backsolve
open LinftySVP.Algorithm (bits bits_mul_bound bits_add_bound bits_sub_bound)
open Edge (Fits FitsTable)

variable {n w Y k : ℕ} {A : Table n} {b offset v : Vec n}

def step (n w : ℕ) : ℕ := w+n+6

def limit (n w : ℕ) := (n+1)*step n w

structure Small (w : ℕ) (A : Table n) (b offset : Vec n) : Prop where
  matrix : FitsTable w A
  target : Fits w b
  shift : Fits w offset

theorem products (h : Small w A b offset) (hv : Fits Y v) (i : Fin n) :
    Fits (w+Y) (fun j => A i j * v j) :=
  fun j => (bits_mul_bound ..).trans (Nat.add_le_add (h.matrix i j) (hv j))

theorem partial_sum (h : Small w A b offset) (hv : Fits Y v) (i : Fin n) (s : Finset (Fin n)) :
    bits (∑ j ∈ s, A i j * v j) ≤ w+Y+n := by
  have card : s.card ≤ n := by simpa using Finset.card_le_univ s
  apply Nat.size_le.mpr
  rw [pow_add _ (w+Y)]
  calc
    _ ≤ ∑ j ∈ s, (A i j * v j).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _j ∈ s, 2^(w+Y) := Finset.sum_le_sum fun j _ =>
      (Nat.size_le.mp (products h hv i j)).le
    _ = 2^(w+Y) * s.card := by simp [Nat.mul_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left (card.trans_lt Nat.lt_two_pow_self) (by positivity)

structure Widths (Y : ℕ) (A : Table n) (b offset v : Vec n) (i : Fin n) : Prop where
  dot : bits (GramCore.dot (A i) v) ≤ Y
  diff : bits (b i - GramCore.dot (A i) v) ≤ Y
  twice : bits (2 * (b i - GramCore.dot (A i) v)) ≤ Y
  top : bits (2 * (b i - GramCore.dot (A i) v) + A i i) ≤ Y
  bottom : bits (2 * A i i) ≤ Y
  rounded : bits (nearest (b i - GramCore.dot (A i) v) (A i i)) ≤ Y
  result : bits (term A b offset i v) ≤ Y

theorem widths (h : Small w A b offset) (hv : Fits Y v) (i : Fin n) :
    Widths (Y+step n w) A b offset v i := by
  have inner : bits (GramCore.dot (A i) v) ≤ w+Y+n := by
    rw [GramCore.dot_eq]; exact partial_sum h hv i Finset.univ
  have diff := bits_sub_bound _ _ ((h.target i).trans (by omega)) inner
  have diag := h.matrix i i
  have twice := (bits_mul_bound 2 _).trans (Nat.add_le_add (show bits 2 ≤ 2 by decide) diff)
  have top := bits_add_bound _ _ twice (diag.trans (by omega))
  have bottom := (bits_mul_bound 2 _).trans (Nat.add_le_add (show bits 2 ≤ 2 by decide) diag)
  have div : bits (nearest (b i - GramCore.dot (A i) v) (A i i)) ≤ 2 + (w+Y+n+1) + 1 :=
    (Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)).trans top
  have add := bits_add_bound _ _ div ((h.shift i).trans (by omega))
  unfold step
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    add.trans (by omega)⟩

theorem next (h : Small w A b offset) (hv : Fits Y v) (i : Fin n) :
    Fits (Y+step n w) (write A b offset i v) := by
  intro j
  rw [write]
  split
  · exact (widths h hv i).result
  · exact (hv j).trans (Nat.le_add_right ..)

theorem bounded (h : Small w A b offset) (hv : Fits Y v) (hk : k ≤ n) :
    Fits (Y+k*step n w) (loop A b offset k v) := by
  induction k generalizing Y v with
  | zero => simpa only [loop, Nat.zero_mul,Nat.add_zero] using hv
  | succ k ih =>
    rw [loop_step _ _ _ (show k < n from hk),Nat.succ_mul,Nat.add_comm (k*step n w),
      ← Nat.add_assoc]
    exact ih (next h hv _) (by omega)

theorem solve_bound (h : Small w A b offset) (hk : k ≤ n) :
    Fits (k*step n w) (solve A b offset k) := by
  have z : Fits 0 (fun _ : Fin n => 0) := fun _ => le_rfl
  simpa only [solve,Nat.zero_add] using bounded h z hk

theorem invariant (h : Small w A b offset) (i : Fin n)
    (hv : Fits ((n-(i.val+1))*step n w) v) :
    Fits ((n-i.val)*step n w) (write A b offset i v) ∧
    Widths (limit n w) A b offset v i := by
  have eq : (n-(i.val+1))*step n w+step n w = (n-i.val)*step n w := by
    rw [← Nat.succ_mul,show (n-(i.val+1)).succ=n-i.val by omega]
  have stepBound := next h hv i
  rw [eq] at stepBound
  have wide : (n-i.val)*step n w ≤ limit n w := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := widths h hv i
  exact ⟨stepBound,by constructor <;> omega⟩

#print axioms limit
#print axioms solve_bound
#print axioms invariant
end CVPRelease.Backsolve
