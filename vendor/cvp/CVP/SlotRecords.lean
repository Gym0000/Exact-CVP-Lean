module

public import CVP.MaskWeight
public import CVP.FixedTree
import Mathlib.Data.List.OfFn

@[expose] public section
namespace CVP.SlotPrefix

/-- The shuffled list of (index, payload) records. -/
def records {α : Type*} {n : ℕ} (a : Fin n → α) (π : Equiv.Perm (Fin n)) :
    List (Fin n × α) :=
  List.ofFn fun i => (π i, a (π i))

/-- Membership in a prefix of `List.ofFn`, valid for every `k` (including `0` and `k > n`). -/
theorem shuffle_mem_take_ofFn {β : Type*} {n : ℕ} (f : Fin n → β) (k : ℕ) (x : β) :
    x ∈ (List.ofFn f).take k ↔ ∃ j : Fin n, j.val < k ∧ f j = x := by
  have hlen : ((List.ofFn f).take k).length = min k n := by
    rw [List.length_take, List.length_ofFn]
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have h1 : i < k := by omega
    have h2 : i < n := by omega
    refine ⟨⟨i, h2⟩, h1, ?_⟩
    simp
  · rintro ⟨j, hj, rfl⟩
    have hjn := j.isLt
    refine ⟨j.val, by omega, ?_⟩
    simp

/-- Prefix membership ↔ mask bit set and payload matches (no distinctness of payloads needed). -/
theorem mem_take_records {α : Type*} {n : ℕ} (a : Fin n → α) (π : Equiv.Perm (Fin n))
    (k : ℕ) (i : Fin n) (x : α) :
    (i, x) ∈ (records a π).take k ↔ prefixMask π k i = true ∧ a i = x := by
  unfold records prefixMask
  rw [shuffle_mem_take_ofFn]
  constructor
  · rintro ⟨j, hj, hji⟩
    simp only [Prod.mk.injEq] at hji
    obtain ⟨rfl, rfl⟩ := hji
    refine ⟨decide_eq_true ?_, rfl⟩
    simpa using hj
  · rintro ⟨hk, rfl⟩
    exact ⟨π.symm i, of_decide_eq_true hk, by simp⟩

/-- The indices in the prefix are pairwise distinct. -/
theorem nodup_fst_take_records {α : Type*} {n : ℕ} (a : Fin n → α)
    (π : Equiv.Perm (Fin n)) (k : ℕ) :
    (List.map Prod.fst ((records a π).take k)).Nodup := by
  have h : (List.map Prod.fst (records a π)).Nodup := by
    unfold records
    rw [List.map_ofFn, List.nodup_ofFn]
    intro x y hxy
    simpa using hxy
  exact List.Nodup.sublist ((List.take_sublist k (records a π)).map Prod.fst) h

/-- The payloads in the prefix are exactly the prefix of the shuffled payload list. -/
theorem map_snd_take_records {α : Type*} {n : ℕ} (a : Fin n → α)
    (π : Equiv.Perm (Fin n)) (k : ℕ) :
    List.map Prod.snd ((records a π).take k) = (List.ofFn fun i => a (π i)).take k := by
  have h : List.map Prod.snd (records a π) = List.ofFn fun i => a (π i) := by
    unfold records
    simp [List.map_ofFn, Function.comp_def]
  rw [List.map_take, h]

variable {n : ℕ}

/-- The analysis mask has the stated mass on an actual prefix with labeled
slots, even when two slots carry the same payload. -/
theorem prefix_records_mass {α : Type*} [DecidableEq α] (a : Fin n → α)
    (p : ℝ) (s : Finset (Fin n)) :
    (∑ z, if ∀ i ∈ s, (i,a i) ∈ (records a ((joint p n).u z)).take ((joint p n).l z)
      then (joint p n).w z else 0) = p ^ s.card := by
  classical
  rw [← sum_mask p s]
  simp_rw [mem_take_records, and_true]
  let M := fun z => prefixMask ((joint p n).u z) ((joint p n).l z)
  let pred := fun b : Fin n → Bool => ∀ i ∈ s, b i = true
  have eq (z : Ω (Fin n)) :
      (if pred (M z) then (joint p n).w z else 0) =
      ∑ b : Fin n → Bool, if pred b then (if M z = b then (joint p n).w z else 0)
        else 0 := by
    rw [← Finset.sum_filter]
    simp [Finset.sum_ite_eq]
  change (∑ z, if pred (M z) then (joint p n).w z else 0) = _
  simp_rw [eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : pred b
  · simp only [h, ↓reduceIte, M, prefix_law]
    exact (ite_eq_left h).symm
  · simp only [h, ↓reduceIte, Finset.sum_const_zero, show ¬∀ i ∈ s, b i = true from h]

end CVP.SlotPrefix
