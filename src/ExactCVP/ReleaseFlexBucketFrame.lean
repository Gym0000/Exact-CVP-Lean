import ExactCVP.ReleaseFlexBucketLayout

/-! # The worker's permitted writes and the caller's protected cells -/

namespace CVPRelease.FlexBucket.Batch

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Pilot

variable {u n k : ℕ} (I : Batch u n k) {m z : Memory}

theorem mem_writes (a : ℕ) :
    a ∈ I.Writes ↔ (20 ≤ a ∧ a < 200) ∨ a = 256 ∨ (214 ≤ a ∧ a < 216) ∨
      (220 ≤ a ∧ a < 222) ∨ (I.l ≤ a ∧ a < I.out-1) ∨
      (I.out ≤ a ∧ a < I.out+2*I.emitted) := by
  simp only [Writes, Finset.mem_union, mem_temps, mem_rg]
  omega

/-- The exact cardinality of the allowed write set. The gap contributes no cell. -/
theorem writes_card (hp : 258 ≤ I.p) :
    I.Writes.card = 185 + 4*u + 4*2^k + 2*I.emitted := by
  have t : temps.card = 181 := by
    unfold temps
    rw [Finset.card_union_of_disjoint (by simp)]
    simp
  have dl := I.low_l hp
  have sep := I.out_eq
  have da : Disjoint temps (rg 214 2) :=
    temps_disjoint_ptrs.mono_right (rg_subset (by decide) (by decide))
  have db : Disjoint (temps ∪ rg 214 2) (rg 220 2) := by
    apply Finset.disjoint_left.mpr
    simp only [Finset.mem_union, mem_temps, mem_rg]
    omega
  have dc : Disjoint (temps ∪ rg 214 2 ∪ rg 220 2) (rg I.l (I.out-1-I.l)) := by
    apply Finset.disjoint_left.mpr
    simp only [Finset.mem_union, mem_temps, mem_rg]
    omega
  have dd : Disjoint (temps ∪ rg 214 2 ∪ rg 220 2 ∪ rg I.l (I.out-1-I.l))
      (rg I.out (2*I.emitted)) := by
    apply Finset.disjoint_left.mpr
    simp only [Finset.mem_union, mem_temps, mem_rg]
    omega
  have card (p q : ℕ) : (rg p q).card = q := by simp [rg]
  rw [Writes, Finset.card_union_of_disjoint dd, Finset.card_union_of_disjoint dc,
    Finset.card_union_of_disjoint db, Finset.card_union_of_disjoint da, t, card, card, card, card]
  omega

theorem writes_bound (good : R.Good u k) (hp : 258 ≤ I.p) :
    I.Writes.card ≤ 185 + 8*u + 2*I.emitted := by
  rw [I.writes_card hp]
  have := good.buckets
  omega

/-- A high write can only hit a key, a table entry or an emitted ID. -/
theorem high_write {a : ℕ} (ha : 256 < a) (hit : a ∈ I.Writes) :
    I.l ≤ a ∧ a < I.out + 2*I.emitted ∧ a ≠ I.out-1 := by
  rw [I.mem_writes] at hit
  have := I.out_eq
  omega

theorem high_frame (fr : SameOutside I.Writes m z) (a : ℕ) (ha : 256 < a)
    (outside : a < I.l ∨ a = I.out-1 ∨ I.out + 2*I.emitted ≤ a) : z a = m a := by
  apply fr
  intro hit
  have := I.high_write ha hit
  omega

theorem reject_frame (hp : 258 ≤ I.p) (fr : SameOutside I.Writes m z)
    (reject : I.Q < I.K) (a : ℕ) (ha : I.out ≤ a) : z a = m a := by
  have := I.low_l hp
  have := I.out_eq
  apply I.high_frame fr a (by omega)
  rw [emitted, ite_eq_right (Nat.not_le.mpr reject)]
  omega

/-- All input words and the descriptor survive any prefix with this frame. -/
theorem loaded_keep (hp : 258 ≤ I.p) (d : I.Loaded m) (fr : SameOutside I.Writes m z) :
    I.Loaded z := by
  have low := I.low_l hp
  have sep := I.out_eq
  have tag_keep (p : ℕ) (xs : List Bool) (lo : 256 < p) (hi : p+xs.length ≤ I.l)
      (tag : B.Tagged m p xs) : B.Tagged z p xs := by
    intro i
    exact (I.high_frame fr _ (by omega) (by omega)).trans (tag i)
  obtain ⟨desc, ta, te, tx⟩ := d
  refine ⟨I.desc_frame desc ?_, tag_keep _ _ ?_ ?_ ta, tag_keep _ _ ?_ ?_ te,
    tag_keep _ _ ?_ ?_ tx⟩
  · intro a ha hb
    apply fr
    rw [mem_writes]
    omega
  all_goals simp only [R.Input.flat_length, List.length_ofFn, l, xp, ep, ap]
  all_goals omega

#print axioms writes_card
#print axioms writes_bound
#print axioms high_frame
#print axioms reject_frame
#print axioms loaded_keep

end CVPRelease.FlexBucket.Batch
