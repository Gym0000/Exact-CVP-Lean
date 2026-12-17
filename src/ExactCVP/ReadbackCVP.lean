import ExactCVP.Base
import ExactCVP.ReadbackWords
import ExactCVP.Link

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace Pilot.R.Check

open Finset Pilot.Connecting CVP.BinaryFiber CVP.Recombination

variable {u n k : ℕ}

section Payload

variable {α β : Type*}

/-- Use the actual position words to fetch payloads. Out-of-range pairs
are discarded on malformed inputs. No fallback element is required. -/
def readPayload (v : Fin u → α) (m : Memory) : List (α × α) :=
  (readWords m).2.2.filterMap fun p =>
    if h : p.1 < u ∧ p.2 < u then some (v ⟨p.1,h.1⟩, v ⟨p.2,h.2⟩) else none

theorem readPayload_eq {I : Input u n k} {m : Memory} (h : I.Answer m) (v : Fin u → α) :
    readPayload v m = I.result.map (fun p => (v p.1, v p.2)) := by
  unfold readPayload
  rw [readWords_eq h]
  simp only [List.filterMap_map]
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro p _
  simp [positions]

theorem readPayload_length {I : Input u n k} {m : Memory} (h : I.Answer m)
    (v : Fin u → α) : (readPayload v m).length = I.emitted := by
  simp only [readPayload_eq h, List.length_map, I.result_length]

/-- Exact criterion for dropping duplicates without changing a list or
its charged length. It only tests collisions on the emitted rows. -/
theorem dedup_length_iff {xs : List α} (hn : xs.Nodup) [DecidableEq β] (v : α → β) :
    (xs.map v).dedup.length = xs.length ↔
      ∀ x ∈ xs, ∀ y ∈ xs, v x = v y → x = y := by
  rw [← List.nodup_map_iff_inj_on hn, List.nodup_iff_length_dedup_eq, List.length_map]

theorem payload_dedup_iff {I : Input u n k} {m : Memory} (h : I.Answer m)
    [DecidableEq α] (v : Fin u → α) :
    (readPayload v m).dedup.length = I.emitted ↔
      ∀ p ∈ I.result, ∀ q ∈ I.result, v p.1 = v q.1 → v p.2 = v q.2 → p = q := by
  rw [readPayload_eq h, ← I.result_length, dedup_length_iff I.result_spec.1]
  simp only [Prod.mk.injEq, and_imp]

theorem readPayload_nodup {I : Input u n k} {m : Memory} (h : I.Answer m)
    {v : Fin u → α} (hv : Function.Injective v) : (readPayload v m).Nodup := by
  rw [readPayload_eq h]
  exact I.result_spec.1.map (fun _ _ he =>
    Prod.ext (hv (congrArg Prod.fst he)) (hv (congrArg Prod.snd he)))

end Payload

section Table

variable {E : Type*} {U : Finset E} (σ : Fin u ≃ ↥U)

/-- Only the original enumeration and the returned memory are needed. -/
def readTable (m : Memory) : List (E × E) :=
  readPayload (fun i => (σ i).val) m

theorem readTable_nodup {I : Input u n k} {m : Memory} (h : I.Answer m) :
    (readTable σ m).Nodup :=
  readPayload_nodup h (fun _ _ he => σ.injective (Subtype.ext he))

end Table

section CVP

variable {E : Type*} [NormedAddCommGroup E] {L : AddSubgroup E} {U : Finset E} {u₀ : E}
  (e : L ≃+ (Fin n → ℤ)) (σ : Fin u ≃ ↥U) (tr : ∀ p ∈ U, p - u₀ ∈ L)
  (φ : Draw k n) (q : List Bool)

/-- The concrete Boolean request for a given draw and cutoff word. -/
noncomputable def trial : Input u n k :=
  ⟨q, boolVec φ.2, boolMatrix φ.1, table e σ tr⟩

variable [InnerProductSpace ℝ E]

noncomputable def visits := ∑ l ∈ selected L e U φ, #(group L U l)

theorem trial_count : (trial e σ tr φ q).K = visits (U := U) e φ :=
  cost_eq_selected e σ tr φ

theorem trial_mem (i j : Fin u) :
    (i,j) ∈ (trial e σ tr φ q).result ↔
      visits (U := U) e φ ≤ B.pack q ∧ tag L (σ i).val (σ j).val ∈ selected L e U φ := by
  have test : (i,j) ∈ (trial e σ tr φ q).trace ↔
      tag L (σ i).val (σ j).val ∈ selected L e U φ :=
    mem_pairs_iff_selected e σ tr φ i j
  rw [Input.result, trial_count, show (trial e σ tr φ q).Q = B.pack q from rfl]
  split <;> simp_all only [true_and, List.not_mem_nil, false_and]

variable {m : Memory}

theorem readWords_count (h : (trial e σ tr φ q).Answer m) :
    (readWords m).2.1 = ∑ l ∈ selected L e U φ, #(group L U l) := by
  rw [readWords_eq h]
  exact trial_count e σ tr φ q

theorem readWords_flag (h : (trial e σ tr φ q).Answer m) :
    (readWords m).1 = decide (visits (U := U) e φ ≤ B.pack q) := by
  rw [readWords_eq h, trial_count]
  rfl

theorem readWords_selected (h : (trial e σ tr φ q).Answer m) (i j : Fin u) :
    (i.val,j.val) ∈ (readWords m).2.2 ↔
      visits (U := U) e φ ≤ B.pack q ∧ tag L (σ i).val (σ j).val ∈ selected L e U φ :=
  (readWords_mem h i j).trans (trial_mem e σ tr φ q i j)

/-- Includes all diagonal pairs which pass the same selection test. -/
theorem readTable_mem (h : (trial e σ tr φ q).Answer m) (x y : E) :
    (x,y) ∈ readTable σ m ↔ visits (U := U) e φ ≤ B.pack q ∧
      x ∈ U ∧ y ∈ U ∧ tag L x y ∈ selected L e U φ := by
  rw [readTable, readPayload_eq h, List.mem_map]
  constructor
  · rintro ⟨⟨i,j⟩, hp, he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨ok,sel⟩ := (trial_mem e σ tr φ q i j).mp hp
    exact ⟨ok,(σ i).property,(σ j).property,sel⟩
  · rintro ⟨ok,hx,hy,sel⟩
    obtain ⟨i,hi⟩ := σ.surjective ⟨x,hx⟩
    obtain ⟨j,hj⟩ := σ.surjective ⟨y,hy⟩
    refine ⟨(i,j), (trial_mem e σ tr φ q i j).mpr ⟨ok,?_⟩, ?_⟩
    · simpa only [hi,hj] using sel
    · simp only [hi,hj]

theorem readTable_group (h : (trial e σ tr φ q).Answer m) (x y : E) :
    (x,y) ∈ readTable σ m ↔ visits (U := U) e φ ≤ B.pack q ∧
      ∃ l ∈ selected L e U φ, (x,y) ∈ group L U l := by
  rw [readTable_mem e σ tr φ q h]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨hx,hy,sel⟩
    exact ⟨_,sel,mem_group.mpr ⟨hx,hy,rfl⟩⟩
  · rintro ⟨l,hl,hg⟩
    obtain ⟨hx,hy,he⟩ := mem_group.mp hg
    exact ⟨hx,hy,he.symm ▸ hl⟩

open scoped Classical

/-- Restrict the decoded list to one actual CVP group. -/
noncomputable def groupRows (m : Memory) (l : E ⧸ L) :=
  (readTable σ m).filter fun p => decide (tag L p.1 p.2 = l)

theorem groupRows_eq (h : (trial e σ tr φ q).Answer m) (l : E ⧸ L) :
    (groupRows σ m l).toFinset =
      if visits (U := U) e φ ≤ B.pack q ∧ l ∈ selected L e U φ then group L U l else ∅ := by
  ext ⟨x,y⟩
  simp only [groupRows, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
    readTable_mem e σ tr φ q h]
  by_cases he : tag L x y = l
  · rw [he]
    split <;> simp only [mem_group, he, Finset.notMem_empty] <;> tauto
  · split <;> simp [mem_group, he]

theorem groupRows_length (h : (trial e σ tr φ q).Answer m) (l : E ⧸ L) :
    (groupRows σ m l).length =
      if visits (U := U) e φ ≤ B.pack q ∧ l ∈ selected L e U φ then #(group L U l) else 0 := by
  have hn : (groupRows σ m l).Nodup := (readTable_nodup σ h).filter _
  rw [← List.toFinset_card_of_nodup hn, groupRows_eq e σ tr φ q h]
  split <;> rfl

/-- After selecting a group the two coordinate sets can be deduplicated
independently. Their cardinalities need not be the charge for this group. -/
theorem groupRows_coordinates [DecidableEq E] (h : (trial e σ tr φ q).Answer m)
    (ok : visits (U := U) e φ ≤ B.pack q) {l : E ⧸ L} (hl : l ∈ selected L e U φ) :
    ((groupRows σ m l).map (fun p => mid p.1 p.2)).toFinset = W L U l ∧
    ((groupRows σ m l).map (fun p => diff p.1 p.2)).toFinset = Z L U l := by
  have rows := groupRows_eq e σ tr φ q h l
  rw [ite_eq_left ⟨ok,hl⟩] at rows
  constructor
  · rw [W, ← rows]
    ext p
    simp
  · rw [Z, ← rows]
    ext p
    simp

end CVP
end Pilot.R.Check
