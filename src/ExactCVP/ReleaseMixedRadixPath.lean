import ExactCVP.ReleaseMixedRadixGrowth

/-!
# Every state of the countdown

The invariant identifies both components of a reachable state. The code
is the residue at the current cut. The stored vector is exactly the final
suffix with its unwritten prefix zeroed.
-/

namespace CVPRelease.MixedRadix

open Spec
open Tiny (Table leafCount branches window center roundQ)

variable {m n H k a u : ℕ} {A : Basis m n} {t : Fin m → ℚ} {g : Table m n}
    {z : Coeff n}

/-- State immediately before the next coordinate at index k-1, or at return if k=0. -/
inductive Reach (A : Basis m n) (t : Fin m → ℚ) (g : Table m n) (a : ℕ) :
    ℕ → Coeff n → ℕ → Prop where
  | start (ha : a < leafCount n) : Reach A t g a n (fun _ => 0) a
  | step {k : ℕ} {x : Coeff n} {v : ℕ} (hk : k < n) (prev : Reach A t g a (k+1) x v) :
      Reach A t g a k (write A t g ⟨k,hk⟩ x (v / leafCount k)) (v % leafCount k)

theorem Reach.invariant (h : Reach A t g a k z u) :
    k ≤ n ∧ u < leafCount k ∧ u = a % leafCount k ∧
      descend A t g k z u = decode A t g a ∧ ∀ j : Fin n, j.val < k → z j = 0 := by
  induction h with
  | start ha => exact ⟨le_rfl,ha,(Nat.mod_eq_of_lt ha).symm,rfl,fun _ _ => rfl⟩
  | @step k x v hk _ ih =>
    obtain ⟨_,hv,he,hd,hzero⟩ := ih
    refine ⟨hk.le,(split_code hv).2.1,?_,?_,?_⟩
    · rw [he, Nat.mod_mod_of_dvd _ (show leafCount k ∣ leafCount (k+1) from dvd_mul_left ..)]
    · rw [descend, dite_eq_left hk] at hd
      exact hd
    · intro j hj
      have ne : j ≠ (⟨k,hk⟩ : Fin n) := fun e => hj.ne (congrArg Fin.val e)
      rw [write, Function.update_of_ne ne, hzero j (by omega)]

theorem Reach.bounded (h : Reach A t g a k z u) (hf : Fields A t g H) :
    Bounded z ((n-k) * increment n H) := by
  induction h with
  | start => intro j; simp
  | @step k x v hk prev ih =>
    rw [show n-k = (n-(k+1))+1 by omega, Nat.succ_mul]
    exact write_bounded hf _ ih (split_code prev.invariant.2.1).1

theorem Reach.suffix_eq (h : Reach A t g a k z u) :
    z = fun j => if k ≤ j.val then decode A t g a j else 0 := by
  obtain ⟨_,_,_,hd,hzero⟩ := h.invariant
  funext j
  split
  · next hj => rw [← hd, suffix _ _ _ _ _ _ _ hj]
  · next hj => exact hzero j (by omega)

theorem reach_at (A : Basis m n) (t : Fin m → ℚ) (g : Table m n)
    (ha : a < leafCount n) (hk : k ≤ n) :
    Reach A t g a k (fun j => if k ≤ j.val then decode A t g a j else 0) (a % leafCount k) := by
  suffices ∃ x v, Reach A t g a k x v by
    obtain ⟨x,v,h⟩ := this
    rw [← h.suffix_eq, ← h.invariant.2.2.1]
    exact h
  induction hk using Nat.decreasingInduction with
  | self => exact ⟨_,_,.start ha⟩
  | of_succ k hk ih =>
    obtain ⟨x,v,h⟩ := ih
    exact ⟨_,_,.step hk h⟩

/-- A direct equation for each output entry using the final suffix. -/
theorem decode_formula (A : Basis m n) (t : Fin m → ℚ) (g : Table m n)
    (ha : a < leafCount n) (i : Fin n) :
    let z := decode A t g a
    z i = roundQ (center A t g i z) +
      ((a % leafCount (i.val+1) / leafCount i.val : ℕ) : ℤ) - window i.val := by
  have h := reach_at A t g ha (show i.val+1 ≤ n from i.isLt)
  have he := congrFun h.invariant.2.2.2.1 i
  rw [coordinate] at he
  dsimp only
  apply he.symm.trans
  rw [center_congr A t g i (y := decode A t g a) (by
    intro j hj
    rw [ite_eq_left (show i.val+1 ≤ j.val from hj)])]

/-- Width of the code limit itself, so an exclusive end counter also fits. -/
def codeBits (n : ℕ) : ℕ := 1 + n * ((n-1)/2 + 2)

theorem count_size (n : ℕ) : (leafCount n).size ≤ codeBits n := by
  have h (k : ℕ) (hk : k ≤ n) : (leafCount k).size ≤ 1 + k * ((n-1)/2 + 2) := by
    induction k with
    | zero => simp [leafCount]
    | succ k ih =>
      have hw := window_size k
      have hb : (branches k).size ≤ k/2 + 2 := by
        rw [Nat.size_le, show k/2+2 = (k/2+1)+1 by omega, pow_succ]
        have := Nat.size_le.mp hw.le
        unfold branches
        omega
      rw [leafCount, Nat.succ_mul]
      exact (ScalarBounds.size_mul hb (ih (by omega))).trans (by omega)
  exact h n le_rfl

theorem count_mono {l : ℕ} (hk : k ≤ l) : leafCount k ≤ leafCount l := by
  induction l, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih => exact ih.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- One uniform certificate before any actual write. -/
structure StepBounds (A : Basis m n) (t : Fin m → ℚ) (g : Table m n)
    (i : Fin n) (z : Coeff n) (u H : ℕ) : Prop where
  code : u < leafCount (i.val+1)
  width : u.size ≤ codeBits n
  divisor : 0 < leafCount i.val ∧ (leafCount i.val).size ≤ codeBits n
  digit : u / leafCount i.val < branches i.val
  digitBits : (u / leafCount i.val).size ≤ i.val/2 + 2
  residue : u % leafCount i.val < leafCount i.val
  suffix : Bounded z ((n-(i.val+1))*increment n H)
  centerRow : CenterHeight A t g i z H (pathBits n H)
  rounded : (roundQ (center A t g i z)).natAbs.size ≤ pathBits n H
  addition : (roundQ (center A t g i z) + (↑(u / leafCount i.val) : ℤ)).natAbs.size ≤
    pathBits n H + 1
  next : Bounded (write A t g i z (u / leafCount i.val)) ((n-i.val)*increment n H)

theorem step_bounds (hf : Fields A t g H) (i : Fin n)
    (h : Reach A t g a (i.val+1) z u) : StepBounds A t g i z u H := by
  have hu := h.invariant.2.1
  obtain ⟨hd,hr,_⟩ := split_code hu
  have hsize := digit_size hd
  have hw := h.bounded hf
  have hl : (n-(i.val+1))*increment n H + increment n H ≤ pathBits n H := by
    rw [← Nat.succ_mul, pathBits]
    exact Nat.mul_le_mul_right _ (by omega)
  have hb := (round_size hf i (fun j _ => hw j)).trans hl
  refine ⟨hu, (Nat.size_le_size (hu.le.trans (count_mono i.isLt))).trans (count_size n),
    ⟨count_pos _,(Nat.size_le_size (count_mono i.isLt.le)).trans (count_size n)⟩,
    hd,hsize,hr,hw,center_height hf i (hw.mono (by omega)),hb,?_,(Reach.step i.isLt h).bounded hf⟩
  apply (Nat.size_le_size (Int.natAbs_add_le ..)).trans
  apply ScalarBounds.size_add hb
  rw [Int.natAbs_natCast]
  have hi : increment n H ≤ pathBits n H := Nat.le_mul_of_pos_left _ i.pos
  exact hsize.trans (le_trans (by unfold increment; omega) hi)

#print axioms codeBits
#print axioms Reach.invariant
#print axioms Reach.bounded
#print axioms Reach.suffix_eq
#print axioms count_mono
#print axioms reach_at
#print axioms decode_formula
#print axioms count_size
#print axioms step_bounds

end CVPRelease.MixedRadix
