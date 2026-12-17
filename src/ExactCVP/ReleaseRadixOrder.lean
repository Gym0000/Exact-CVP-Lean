import ExactCVP.ReleaseRadixInPlace

/-! Stable least-significant-bit iteration, with no key-indexed allocation. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Radix

variable {w : Window} {u src dst q p j b : ℕ} {f : Fin u → ℕ} {m : Memory}
variable {xs : List (Fin u)}

/-- The two physical ranges and the local bit budgets. The place can exceed both
the number of rows and the largest memory address. -/
structure Layout (w : Window) (src dst u b j : ℕ) : Prop where
  sourceHigh : 256 < src
  destHigh : 256 < dst
  separate : apart src u dst u
  sourceEnd : src + u ≤ w.hi
  destEnd : dst + u ≤ w.hi
  keyWidth : b ≤ (w.env 0).width
  placeWidth : j < (w.env 0).width

theorem Layout.fits (lay : Layout w src dst u b j) (bound : ∀ i, f i < 2^b) :
    Fits w src dst (2^j) f :=
  ⟨lay.sourceHigh, lay.destHigh, lay.separate, lay.sourceEnd, lay.destEnd,
    fun i => (Nat.size_le.mpr (bound i)).trans lay.keyWidth,
    Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) lay.placeWidth)⟩

theorem scatter_perm (f : Fin u → ℕ) (p : ℕ) (xs : List (Fin u)) :
    (scatter f p xs).Perm xs := by
  have neg : select f p true = fun i => !(select f p false i) := by
    funext i
    have h : f i / p % 2 = 0 ∨ f i / p % 2 = 1 := by omega
    rcases h with h | h <;> simp [select, h]
  unfold scatter bucket
  rw [neg]
  exact List.filter_append_perm _ _

/-- Equal keys retain their entire subsequence, including repeated IDs. -/
theorem scatter_stable (f : Fin u → ℕ) (p : ℕ) (xs : List (Fin u)) (c : ℕ) :
    (scatter f p xs).filter (fun i => f i == c) = xs.filter (fun i => f i == c) := by
  have eq (one : Bool) : (bucket f p one xs).filter (fun i => f i == c) =
      if c / p % 2 == one.toNat then xs.filter (fun i => f i == c) else [] := by
    unfold bucket
    rw [List.filter_filter]
    have same : (fun i => (f i == c) && select f p one i) =
        (fun i => (f i == c) && (c / p % 2 == one.toNat)) := by
      funext i
      by_cases h : f i = c
      · simp [select, h]
      · simp [show (f i == c) = false by simp [h]]
    rw [same]
    cases h : (c / p % 2 == one.toNat) <;> simp
  rw [scatter, List.filter_append, eq, eq]
  have bit : c / p % 2 = 0 ∨ c / p % 2 = 1 := by omega
  rcases bit with bit | bit <;> simp [bit]

def passes (f : Fin u → ℕ) (xs : List (Fin u)) : ℕ → List (Fin u)
  | 0 => xs
  | j+1 => scatter f (2^j) (passes f xs j)

theorem passes_perm (f : Fin u → ℕ) (xs : List (Fin u)) (j : ℕ) :
    (passes f xs j).Perm xs := by
  induction j with
  | zero => exact List.Perm.refl _
  | succ j ih => exact (scatter_perm _ _ _).trans ih

theorem passes_stable (f : Fin u → ℕ) (xs : List (Fin u)) (j c : ℕ) :
    (passes f xs j).filter (fun i => f i == c) = xs.filter (fun i => f i == c) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [passes, scatter_stable, ih]

theorem passes_order (f : Fin u → ℕ) (xs : List (Fin u)) (j : ℕ) :
    (passes f xs j).Pairwise (fun a b => f a % 2^j ≤ f b % 2^j) := by
  induction j with
  | zero =>
    rw [passes]
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons (by intro y _; simp [Nat.mod_one]) ih
  | succ j ih =>
    let ys := passes f xs j
    let p := 2^j
    have pos : 0 < p := Nat.pow_pos (by decide)
    have digit (one : Bool) (i : Fin u) (hi : i ∈ bucket f p one ys) :
        f i / p % 2 = one.toNat := by
      exact beq_iff_eq.mp (List.mem_filter.mp hi).2
    have within (one : Bool) : (bucket f p one ys).Pairwise
        (fun a b => f a % (p*2) ≤ f b % (p*2)) := by
      refine List.Pairwise.imp_of_mem ?_ (ih.filter (select f p one))
      intro a b ha hb hab
      rw [Nat.mod_mul, Nat.mod_mul (x := f b), digit one a ha, digit one b hb]
      exact Nat.add_le_add_right hab _
    rw [passes, scatter, pow_succ, List.pairwise_append]
    refine ⟨within false, within true, ?_⟩
    intro a ha b hb
    change f a % (p*2) ≤ f b % (p*2)
    rw [Nat.mod_mul, Nat.mod_mul (x := f b), digit false a ha, digit true b hb]
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one]
    have := Nat.mod_lt (f a) pos
    omega

theorem passes_sorted (bound : ∀ i, f i < 2^b) (xs : List (Fin u)) :
    (passes f xs b).Pairwise (fun a b => f a ≤ f b) := by
  apply (passes_order f xs b).imp
  intro i j h
  rwa [Nat.mod_eq_of_lt (bound i), Nat.mod_eq_of_lt (bound j)] at h

end CVPRelease.Radix
