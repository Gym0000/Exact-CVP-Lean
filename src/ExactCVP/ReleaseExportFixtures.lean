import ExactCVP.ReleaseExportObservation

/-!
# Concrete ABI fixtures

These finite maps witness allowed initial states for boundary theorems.
Their construction is purely mathematical and is absent from the program.
-/

namespace CVPRelease.Export
open LinftySVP.Algorithm Guest

namespace Fixtures

variable {F out cap B : ℕ} {g : Memory} {xs : List ℕ} {dirty : ℕ → ℤ}

def lowWord (F out cap len : ℕ) (dirty : ℕ → ℤ) (a : ℕ) : ℤ :=
  if a = 221 then len
  else if a = 220 then F
  else if a = 222 then 1
  else if a = 216 then out
  else if a = 217 then cap
  else dirty a

def word (F out cap : ℕ) (g : Memory) (xs : List ℕ) (dirty : ℕ → ℤ) (a : ℕ) : ℤ :=
  let j := (a-F)/2
  if a < F then lowWord F out cap xs.length dirty a
  else if a = data F j then g j
  else (xs[j]?.map fun d => (data F d : ℤ)).getD 0

theorem word_data (F out cap : ℕ) (g : Memory) (xs : List ℕ) (dirty : ℕ → ℤ) (i : ℕ) :
    word F out cap g xs dirty (data F i) = g i := by
  have index : (data F i - F)/2 = i := by unfold data; omega
  simp [word, index, Nat.not_lt.mpr (Heap.le_data F i)]

theorem word_slot (F out cap : ℕ) (g : Memory) (xs : List ℕ) (dirty : ℕ → ℤ) (i : ℕ) :
    word F out cap g xs dirty (slot F i) = (xs[i]?.map fun d => (data F d : ℤ)).getD 0 := by
  have index : (slot F i - F)/2 = i := by unfold slot; omega
  simp [word, index, Nat.not_lt.mpr (Heap.le_slot F i), Heap.slot_data_ne]

noncomputable def host (F out cap : ℕ) (g : Memory) (xs : List ℕ) (dirty : ℕ → ℤ) : Memory :=
  Finsupp.onFinset ((Finset.range (slot F xs.length)) ∪ g.support.image (data F))
    (word F out cap g xs dirty) (by
      intro a nz
      by_cases lo : a < F
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr (lo.trans_le (Heap.le_slot ..)))
      rcases Guest.partition F a (by omega) with eq | eq
      · generalize (a-F)/2 = i at eq
        rw [eq, word_data] at nz
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨i, Finsupp.mem_support_iff.mpr nz, eq.symm⟩)
      · generalize (a-F)/2 = i at eq
        rw [eq, word_slot] at nz
        have lt : i < xs.length := by
          by_contra! le
          simp [List.getElem?_eq_none le] at nz
        exact Finset.mem_union_left _ (Finset.mem_range.mpr (by unfold slot at *; omega)))

theorem host_low {a : ℕ} (ha : a < F) :
    host F out cap g xs dirty a = lowWord F out cap xs.length dirty a := by
  simp [host, word, ha]

theorem input (low : 257 ≤ out) (room : out+1+cap ≤ F)
    (covered : ∀ a, g a ≠ 0 → a ∈ xs) (dirty : ℕ → ℤ) :
    Input F out cap g xs (host F out cap g xs dirty) := by
  refine ⟨?_, ⟨word_data F out cap g xs dirty, word_slot F out cap g xs dirty, covered⟩, ?_, ?_, low, room⟩
  · unfold Regs
    rw [host_low (by omega : 220 < F), host_low (by omega : 221 < F), host_low (by omega : 222 < F)]
    simp [lowWord]
  · rw [host_low (by omega : 216 < F)]
    rfl
  · rw [host_low (by omega : 217 < F)]
    rfl

/-- Same guest in both examples, with a header of two and a sparse payload. -/
noncomputable def two : Memory := Finsupp.single 0 2

def history (n : ℕ) : List ℕ := 0 :: List.replicate n n

noncomputable def sample (n : ℕ) : Memory := host 260 257 2 two (history n) (fun _ => 0)

theorem sample_input (n : ℕ) : Input 260 257 2 two (history n) (sample n) := by
  apply input (by decide) (by decide)
  intro a ha
  by_cases eq : a = 0
  · simp [eq, history]
  · exact (ha (Finsupp.single_eq_of_ne eq)).elim

theorem wide_count (B : ℕ) : B < addressBits (history (2^B)).length := by
  have h : B < addressBits (2^B) := by change B < Nat.size (2^B); rw [Nat.size_pow]; omega
  exact h.trans_le (Nat.size_le_size (by simp [history]))

/-- The only differences are the count and extra slots containing extremely
wide addresses. Both histories cover the same nonzero guest cells. -/
theorem indistinguishable (B : ℕ) : Affordable B (sample (2^B)) (sample 0) := by
  intro a width
  have long := sample_input (2^B)
  have short := sample_input 0
  by_cases lo : a < 260
  · by_cases eq : a = 221
    · rw [eq, long.regs.2.1, Address.cast_bits] at width
      exact ((wide_count B).not_ge width).elim
    · unfold sample
      rw [host_low lo, host_low lo]
      simp only [lowWord, ite_eq_right eq]
  rcases Guest.partition 260 a (by omega) with eq | eq
  · rw [eq, long.image.values, short.image.values]
  · generalize (a-260)/2 = i at eq
    rw [eq, long.image.journal, short.image.journal]
    rw [eq, long.image.journal] at width
    cases i with
    | zero => rfl
    | succ j =>
      by_cases lt : j < 2^B
      · have big : B < addressBits (data 260 (2^B)) := by
          apply lt_of_lt_of_le (b := addressBits (2^B))
          · change B < Nat.size (2^B)
            rw [Nat.size_pow]
            omega
          · exact Nat.size_le_size (by unfold data; omega)
        simp [history, List.getElem?_eq_getElem (by simpa using lt :
          j < (List.replicate (2^B) (2^B : ℕ)).length)] at width
        exact (big.not_ge width).elim
      · simp [history, List.getElem?_eq_none (show (List.replicate (2^B) (2^B : ℕ)).length ≤ j
          by simp; omega)]

end Fixtures
end CVPRelease.Export
