import ExactCVP.ReleaseGroupGateRun

/-! # Prefix protection of the live inputs, tape, IDs and unused allocation -/

namespace CVPRelease.GroupGate

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open Edge (TableAt RowAt ExactRun)
open GroupBuild (Below)
open TileRows (hashPairs chosen)
open FlexBucket (emitted pairedIDs)


variable {m n : ℕ} {D : Data m n} {a : D.Draw} {s z : Memory}

variable {j : ℕ}

/-- On rejection there are just nine permitted destinations, all low.
On acceptance the upper boundary is the end of the used descriptors. -/
theorem write_cases (hit : j ∈ writes D a) :
    ((j = 26 ∨ j = 27 ∨ (250 ≤ j ∧ j ≤ 256)) ∨
      D.Pass a ∧ ((20 ≤ j ∧ j < 30) ∨ (200 ≤ j ∧ j ≤ 208) ∨
        (210 ≤ j ∧ j ≤ 249) ∨
        ((D.src a).d ≤ j ∧ j < (D.plan a).desc + 2*D.groups a))) := by
  rw [writes,Finset.mem_union] at hit
  rcases hit with low | rest
  · left
    simp only [guardRegs,Finset.mem_insert,Finset.mem_singleton] at low
    omega
  by_cases ok : D.Pass a
  · rw [ite_eq_left ok,Finset.mem_union] at rest
    rcases rest with setup | build
    · simp only [setupRegs,Finset.mem_insert,Finset.mem_singleton] at setup
      exact or_iff_not_imp_left.mpr fun h => ⟨ok,by omega⟩
    rcases GroupBuild.write_location build with low | high
    · unfold GroupBuild.Low at low
      exact or_iff_not_imp_left.mpr fun h => ⟨ok,by omega⟩
    · exact .inr ⟨ok,.inr (.inr (.inr high))⟩
  · rw [ite_eq_right ok] at rest
    simp only [rejectRegs,Finset.mem_insert,Finset.mem_singleton] at rest
    left
    omega

/-- First word that the caller can reuse. A rejection consumes no new
high memory, even when the worker already emitted the full ID stream. -/
def Data.next (D : Data m n) (a : D.Draw) :=
  if D.Pass a then (D.plan a).next else (D.src a).d

theorem after_ids (D : Data m n) (a : D.Draw) : (D.src a).d ≤ D.next a := by
  rw [Data.next,Data.plan,GroupBuild.plan_end]
  split <;> omega

theorem end_bound (D : Data m n) (a : D.Draw) :
    (D.plan a).desc + 2*D.groups a ≤ (D.plan a).next := by
  have h : D.groups a ≤ D.e a := GroupBuild.groups_le ..
  simp only [Data.plan,GroupBuild.plan]
  omega

structure Preserved (D : Data m n) (a : D.Draw) (s z : Memory) : Prop where
  outside : SameOutside (writes D a) s z
  saved : ∀ j, 30 ≤ j → j < 200 → z j = s j
  index : z 209 = s 209
  prior : ∀ j, 256 < j → j < (D.src a).d → z j = s j
  above : ∀ j, D.next a ≤ j → z j = s j
  unused : ∀ j, (D.plan a).desc + 2*D.groups a ≤ j → z j = s j
  failed : ¬D.Pass a → ∀ j, 256 < j → z j = s j

theorem preserve (l : Layout D) (fr : SameOutside (writes D a) s z) :
    Preserved D a s z := by
  have hi := (l.space a).start
  have endpt : (D.src a).d ≤ (D.plan a).desc + 2*D.groups a := by
    simp only [Data.plan,GroupBuild.plan]
    omega
  refine ⟨fr,?_,?_,?_,?_,?_,?_⟩
  · intro j lo lt
    exact fr j (fun hit => by have := write_cases hit; omega)
  · exact fr _ (fun hit => by have := write_cases hit; omega)
  · intro j hj lt
    exact fr j (fun hit => by have := write_cases hit; omega)
  · intro j hj
    apply fr
    intro hit
    have := after_ids D a
    rcases write_cases hit with low | ⟨ok,loc⟩
    · omega
    · have := end_bound D a
      rw [Data.next,ite_eq_left ok] at hj
      omega
  · intro j hj
    exact fr j (fun hit => by have := write_cases hit; omega)
  · intro fail j hj
    exact fr j (fun hit => (write_cases hit).elim (fun _ => by omega) (fun h => fail h.1))

theorem Preserved.resident (f : Preserved D a s z) (l : Layout D) (h : Resident D s) :
    Resident D z :=
  h.keep l (fun j lo hi => f.saved j (by omega) (by omega))
    (fun j hi lt => f.prior j hi (lt.trans_le (D.past.le.trans (Nat.le_add_right ..))))

theorem Preserved.ids (f : Preserved D a s z) (l : Layout D)
    (h : LabelMaterial.IdsAt s D.base (D.ids a)) : LabelMaterial.IdsAt z D.base (D.ids a) := by
  have high : 256 < D.base := by have := l.high; have := D.past; omega
  intro i
  have lt : i.val < D.e a := i.isLt
  refine ⟨(f.prior _ (by omega) ?_).trans (h i).1,(f.prior _ (by omega) ?_).trans (h i).2⟩ <;>
    change _ < D.base + 2*D.e a <;> omega

/-- Relative to the original entry, the draw bits and every emitted pair
remain present, regardless of the decision on the fixed charge. -/
structure Frame (D : Data m n) (a : D.Draw) (s z : Memory) : Prop where
  outside : SameOutside (BucketJoint.writes D.p D.Q D.xs a ∪ writes D a) s z
  saved : ∀ j, 46 ≤ j → j < 200 → z j = s j
  high : ∀ j, 256 < j → (j < D.p ∨ j = D.base-1 ∨ D.next a ≤ j) → z j = s j
  resident : Resident D z
  worker : BucketDraw.Entry z D.u n D.Q D.rows D.p
  tape : TapeRAM.Resident z D.p (BucketDraw.encode a)
  ids : LabelMaterial.IdsAt z D.base (D.ids a)

theorem frame {P : Program} {t y : State} {i : ℕ} (h : Input D t.mem) (d : D.Paid P t a y i)
    (f : Preserved D a y.mem z) : Frame D a t.mem z := by
  have low (j : ℕ) (lo : 46 ≤ j) (hi : j < 200) :=
    (f.saved j (by omega) hi).trans (d.frame.saved j lo hi)
  have stop : (D.src a).d = D.base + 2*D.e a := rfl
  have := D.past
  have := h.layout.high
  refine ⟨d.frame.outside.union_trans f.outside,low,?_,
    f.resident h.layout (entry_of_paid h d).resident,
    h.worker.frame (d.frame.outside.union_trans f.outside) ?_,?_,
    f.ids h.layout d.output.result.ids⟩
  · intro j hj sep
    have hj' : j < (D.src a).d ∨ D.next a ≤ j := by omega
    rw [hj'.elim (f.prior j hj) (f.above j)]
    exact d.frame.high j hj (sep.imp_right (Or.imp_right ((after_ids D a).trans ·)))
  · intro j lo hi hit
    rcases Finset.mem_union.mp hit with old | new
    · have hit' := BucketJoint.write_cases old
      change _ ∨ _ ∨ _ ∨ _ ∨ (D.p ≤ j ∧ j < D.base - 1) ∨ (D.base ≤ j ∧ _) at hit'
      omega
    · have := write_cases new
      omega
  · intro i
    refine (f.prior _ (by omega) ?_).trans (d.tape i)
    have len : i.val < BucketDraw.len D.u n := i.isLt
    have base : D.p + BucketDraw.len D.u n ≤ D.base := by
      rw [Data.base,BucketJoint.out_eq]; omega
    omega

#print axioms write_cases
#print axioms after_ids
#print axioms end_bound
#print axioms Preserved.resident
#print axioms Preserved.ids
#print axioms preserve
#print axioms frame

end CVPRelease.GroupGate
