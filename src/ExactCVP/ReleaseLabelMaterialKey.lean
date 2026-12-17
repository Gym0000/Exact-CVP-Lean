import ExactCVP.ReleaseTwiceCoeff
import ExactCVP.ReleaseMatVec
import ExactCVP.ReleaseScoreRAM

namespace CVPRelease.LabelMaterial

open LinftySVP.Algorithm (Memory bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)

variable {u r m n w : ℕ}

/-- Occurrences are indexed independently of their payloads. -/
abbrev Pairs (r u : ℕ) := Fin r → Fin u × Fin u

def sums (A : IntTable u n) (h : Fin n → ℤ) (p : Pairs r u) : IntTable r n :=
  fun i j => A (p i).1 j + A (p i).2 j + h j

def diffs (A : IntTable u n) (p : Pairs r u) : IntTable r n :=
  fun i j => A (p i).1 j - A (p i).2 j

/-- Structural counter for the executable fold. -/
def digits (x : Fin n → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | t+1, k => if h : k < n then 2 * digits x t (k+1) + x ⟨k,h⟩ % 2 else 0

/-- Fold the suffix [k,n) from high index to low, with bit k least significant. -/
def pack (x : Fin n → ℤ) (k : ℕ) : ℤ := digits x (n-k) k

theorem pack_unfold (x : Fin n → ℤ) (k : ℕ) :
    pack x k = if h : k < n then 2 * pack x (k+1) + x ⟨k,h⟩ % 2 else 0 := by
  unfold pack
  by_cases hk : k < n
  · rw [show n-k = n-(k+1)+1 by omega, digits]
  · rw [Nat.sub_eq_zero_of_le (by omega : n ≤ k), digits, dite_eq_right hk]

def keys (A : IntTable u n) (p : Pairs r u) : Fin r → ℤ :=
  fun i => pack (diffs A p i) 0

theorem pack_end (x : Fin n → ℤ) : pack x n = 0 := by rw [pack_unfold, dite_eq_right (by omega)]

theorem pack_step (x : Fin n → ℤ) (i : Fin n) :
    pack x i.val = 2 * pack x (i.val+1) + x i % 2 := by
  rw [pack_unfold, dite_eq_left i.isLt]

theorem pack_bounds (x : Fin n → ℤ) (k : ℕ) :
    0 ≤ pack x k ∧ pack x k < 2^(n-k) := by
  by_cases hk : k < n
  · have ih := pack_bounds x (k+1)
    rw [pack_unfold, dite_eq_left hk, show n-k = (n-(k+1))+1 by omega, pow_succ]
    omega
  · rw [pack_unfold, dite_eq_right hk]
    exact ⟨le_rfl, by positivity⟩
termination_by n-k

theorem pack_bits (x : Fin n → ℤ) (k : ℕ) : bits (pack x k) ≤ n-k := by
  obtain ⟨lo, hi⟩ := pack_bounds x k
  apply Nat.size_le.mpr
  exact_mod_cast (show (↑(pack x k).natAbs : ℤ) < 2^(n-k) by
    rw [Int.natCast_natAbs, abs_of_nonneg lo]
    exact hi)

theorem pack_eq (x y : Fin n → ℤ) (k : ℕ) :
    pack x k = pack y k ↔ ∀ j : Fin n, k ≤ j.val → x j % 2 = y j % 2 := by
  by_cases hk : k < n
  · let i : Fin n := ⟨k,hk⟩
    have a : pack x k = 2 * pack x (k+1) + x i % 2 := pack_step x i
    have b : pack y k = 2 * pack y (k+1) + y i % 2 := pack_step y i
    have ih := pack_eq x y (k+1)
    constructor
    · intro e j hj
      by_cases eq : j.val = k
      · rw [show j = i from Fin.ext eq]
        omega
      exact ih.mp (by omega) j (by omega)
    · intro h
      have := ih.mpr (fun j hj => h j (by omega))
      have := h i le_rfl
      omega
  · rw [pack_unfold, dite_eq_right hk, pack_unfold, dite_eq_right hk]
    exact ⟨fun _ j hj => by omega, fun _ => rfl⟩
termination_by n-k

/-- Equality of packed machine keys is exactly equality of the parity vectors. -/
theorem label_iff (a b c d : Fin n → ℤ) :
    pack (fun j => a j - b j) 0 = pack (fun j => c j - d j) 0 ↔
      Twice.label a b = Twice.label c d := by
  rw [pack_eq, funext_iff]
  simp [Twice.label]

theorem keys_iff (A : IntTable u n) (p : Pairs r u) (i j : Fin r) :
    keys A p i = keys A p j ↔
      Twice.label (A (p i).1) (A (p i).2) = Twice.label (A (p j).1) (A (p j).2) :=
  label_iff ..

theorem sum_bits {a b c : ℤ} (ha : bits a ≤ w) (hb : bits b ≤ w) (hc : bits c ≤ w) :
    bits (a+b+c) ≤ w+2 :=
  bits_add_bound _ _ (bits_add_bound _ _ ha hb) (hc.trans (Nat.le_succ w))

theorem rows_fit {A : IntTable u n} {h : Fin n → ℤ}
    (ha : FitsTable w A) (hh : Fits w h) (p : Pairs r u) :
    FitsTable (w+2) (sums A h p) ∧ FitsTable (w+1) (diffs A p) ∧ Fits n (keys A p) :=
  ⟨fun i j => sum_bits (ha (p i).1 j) (ha (p i).2 j) (hh j),
   fun i j => bits_sub_bound _ _ (ha (p i).1 j) (ha (p i).2 j),
   fun i => pack_bits (diffs A p i) 0⟩

#print axioms pack
#print axioms keys
#print axioms keys_iff
#print axioms rows_fit

end CVPRelease.LabelMaterial
