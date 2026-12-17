module

public import RSA.RAM.Lib.Frame

/-! Interval, memory and word-width facts for the library ABI. -/

public section

namespace RSA.RAM.Lib.Compose

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main

@[simp] theorem mem_rg {a p n : ℕ} : a ∈ rg p n ↔ p ≤ a ∧ a < p+n :=
  Finset.mem_Ico

@[simp] theorem rg_zero (p : ℕ) : rg p 0 = ∅ := by
  ext a
  simp

@[simp] theorem rg_one (p : ℕ) : rg p 1 = {p} := by
  ext a
  simp only [mem_rg, Finset.mem_singleton]
  omega

theorem rg_subset {p n q l : ℕ} (left : q ≤ p) (right : p+n ≤ q+l) :
    rg p n ⊆ rg q l := by
  intro a ha
  obtain ⟨lo, hi⟩ := mem_rg.mp ha
  exact mem_rg.mpr ⟨left.trans lo, hi.trans_le right⟩

theorem rg_mono {p n l : ℕ} (h : n ≤ l) : rg p n ⊆ rg p l :=
  rg_subset le_rfl (Nat.add_le_add_left h p)

theorem rg_split (p n l : ℕ) : rg p (n+l) = rg p n ∪ rg (p+n) l := by
  ext a
  simp only [Finset.mem_union, mem_rg]
  omega

theorem rg_succ_front (p n : ℕ) : rg p (n+1) = {p} ∪ rg (p+1) n := by
  rw [Nat.add_comm n 1, rg_split, rg_one]

theorem apart_symm {p n q l : ℕ} : apart p n q l ↔ apart q l p n :=
  or_comm

theorem apart_disjoint {p n q l : ℕ} (h : apart p n q l) :
    Disjoint (rg p n) (rg q l) := by
  apply Finset.disjoint_left.mpr
  intro a hp hq
  obtain ⟨hp₁, hp₂⟩ := mem_rg.mp hp
  obtain ⟨hq₁, hq₂⟩ := mem_rg.mp hq
  rcases h with h | h <;> omega

@[simp] theorem mem_temps {a : ℕ} : a ∈ temps ↔ (20 ≤ a ∧ a < 200) ∨ a = 256 := by
  simp [temps, or_comm]

theorem ctl_mem_temps : ctl ∈ temps :=
  mem_temps.mpr (Or.inr (show ctl = 256 from rfl))

theorem temps_disjoint_rg {p n : ℕ} (lo : 256 < p) : Disjoint temps (rg p n) := by
  apply Finset.disjoint_left.mpr
  simp only [mem_temps, mem_rg]
  intro a ht hr
  omega

theorem temps_disjoint_ptrs : Disjoint temps (rg 200 56) := by
  apply Finset.disjoint_left.mpr
  simp only [mem_temps, mem_rg]
  intro a ht hr
  omega

theorem frame_mono {E F : Finset ℕ} {m u : Memory} (h : SameOutside E m u) (hEF : E ⊆ F) :
    SameOutside F m u :=
  h.mono hEF

theorem frame_union_trans {E F : Finset ℕ} {m u v : Memory}
    (h : SameOutside E m u) (g : SameOutside F u v) : SameOutside (E ∪ F) m v :=
  h.union_trans g

theorem wordsAt_frame {E : Finset ℕ} {m u : Memory} {p : ℕ} {xs : List ℤ}
    (h : WordsAt m p xs) (fr : SameOutside E m u) (sep : Disjoint E (rg p xs.length)) :
    WordsAt u p xs := by
  intro i
  have hi : p+i.val ∈ rg p xs.length := mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩
  exact (fr _ (fun he => Finset.disjoint_left.mp sep he hi)).trans (h i)

@[simp] theorem wordsAt_nil (m : Memory) (p : ℕ) : WordsAt m p [] := by
  intro i
  exact Fin.elim0 i

theorem wordsAt_cons {m : Memory} {p : ℕ} {x : ℤ} {xs : List ℤ} :
    WordsAt m p (x :: xs) ↔ m p = x ∧ WordsAt m (p+1) xs := by
  constructor
  · intro h
    refine ⟨by simpa using h 0, fun i => ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm 1] using h i.succ
  · rintro ⟨head, tail⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using head
    · simpa [Nat.add_assoc, Nat.add_comm 1] using tail j

theorem wordsAt_get {m : Memory} {p : ℕ} {xs : List ℤ} (h : WordsAt m p xs)
    (i : ℕ) (hi : i < xs.length) : m (p+i) = xs[i] :=
  h ⟨i, hi⟩

theorem ptrsAt_get {m : Memory} {ps : List ℕ} (h : PtrsAt m ps)
    (i : ℕ) (hi : i < ps.length) : m (200+i) = (ps[i] : ℤ) :=
  h ⟨i, hi⟩

theorem ptrsAt_of_wordsAt {m : Memory} {ps : List ℕ}
    (h : WordsAt m 200 (ps.map Int.ofNat)) : PtrsAt m ps := by
  intro i
  have hi : i.val < (ps.map Int.ofNat).length := by simp
  simpa [List.get_eq_getElem] using wordsAt_get h i.val hi

theorem ptrsAt_frame {E : Finset ℕ} {m u : Memory} {ps : List ℕ}
    (h : PtrsAt m ps) (fr : SameOutside E m u) (sep : Disjoint E (rg 200 ps.length)) :
    PtrsAt u ps := by
  intro i
  have hi : 200+i.val ∈ rg 200 ps.length := mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩
  exact (fr _ (fun he => Finset.disjoint_left.mp sep he hi)).trans (h i)

theorem address_bits_le {w : Window} {i : ℕ} (hi : i ≤ w.hi) :
    bits (i : ℤ) ≤ addressBits w.hi :=
  Nat.size_le_size hi

theorem address_word {w : Window} {i : ℕ} (hi : i ≤ w.hi) :
    bits (i : ℤ) ≤ (w.env 0).width := by
  have hw := address_bits_le hi
  simpa only [Window.env, Nat.max_zero] using
    hw.trans (show addressBits w.hi ≤ w.width + addressBits w.hi + 2 by omega)

theorem data_word {w : Window} {z : ℤ} (h : bits z ≤ w.width) : bits z ≤ (w.env 0).width :=
  h.trans (by simp [Window.env]; omega)

@[simp] theorem bank_address_zero (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

end RSA.RAM.Lib.Compose
