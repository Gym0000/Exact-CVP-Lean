import ExactCVP.ReleaseFuelRateOrder

/-! # Prefix charges and address growth without measured return widths -/
namespace CVPRelease.FuelRate

open CVP.Parameters (Schedule Cost Fits HasRate cold hot labels table alpha)
open LinftySVP.Algorithm (Program State bits)
open Finset (range)
open FinishRate (cells cellBits payloadBits batchBits total)
open Spec (Basis Coeff)
open InputBounds (W)
open ForestInput (moving)

variable {sch : Schedule} {m n L k i j N P f g : ℕ} {C : ℕ → Call} {F : ℕ → ℕ}
  {B : Basis m n} {t : Fin m → ℚ} {st : CVPBase.LLLState m n}
  {tags : Tags n} {site : ℕ → Site} {us : List (Coeff n)} {roots : ℕ → List (Coeff n)}
  {S : Program} {U : Cost}

def tails (C : ℕ → Call) (i : ℕ) := (C i).tail

/-- An order-independent summary of the numerical information for use by
the allocator. The chronological construction below proves the total. -/
structure Inventory (sch : Schedule) (n L : ℕ) (C : ℕ → Call) (N : ℕ) : Prop where
  issued : ∀ i < N, Issued (C i) L ∧ (C i).n = n
  weight : total (tails C) N ≤ scheduleMass sch n L

theorem Scan.inventory (ok : Regime.Valid sch n)
    (h : InputBounds.BeforeTables B t st L k)
    (move : us ∈ (moving st.basis RecPlan.fair (NetCall.service S U) sch 4).support)
    (scan : Scan st.basis t sch us tags site roots N) :
    Inventory sch n L (calls st.basis t sch us tags site roots) N := by
  let A := st.basis
  let D := directCount A sch
  let E := hotCount A sch
  let C := calls A t sch us tags site roots
  let X := mass n L (n-labels sch n) (cold sch n)
  let Y := mass n L (table n) (hot sch n)
  let fee (i : ℕ) := if i < D then X else Y
  have full : N ≤ D+E := scan.length.trans_eq (shape ..)
  have per (i : ℕ) (hi : i < N) : (C i).weight ≤ fee i := by
    obtain ⟨data,rank,_,_,_,kind⟩ := scan.issued ok h move hi
    have pay : (C i).weight ≤ mass n L (C i).a (C i).d := data.mass_le
    change (if i < D then (C i).a = n-labels sch n ∧ (C i).d = cold sch n
      else (C i).a = table n ∧ (C i).d = hot sch n) at kind
    unfold fee
    split at kind <;> rename_i branch
    · rw [ite_eq_left branch,← show mass n L (C i).a (C i).d = X by rw [kind.1,kind.2]]
      exact pay
    · rw [ite_eq_right branch,← show mass n L (C i).a (C i).d = Y by rw [kind.1,kind.2]]
      exact pay
  refine ⟨fun i hi => ⟨(scan.issued ok h move hi).1,rfl⟩,?_⟩
  have len : D ≤ W L := h.grid.filtered _
  have reps : E ≤ W L * (2 * repetitions sch n) := Nat.mul_le_mul_right _ (h.grid.pairs _ _)
  have coldSum : (∑ i ∈ range D, fee i) = D*X := by
    rw [Finset.sum_congr rfl (g := fun _ => X)
      (fun _ hi => ite_eq_left (Finset.mem_range.mp hi)),Finset.sum_const,Finset.card_range,smul_eq_mul]
  have hotSum : (∑ i ∈ range E, fee (D+i)) = E*Y := by
    rw [Finset.sum_congr rfl (g := fun _ => Y)
      (fun i _ => ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right D i))),Finset.sum_const,
      Finset.card_range,smul_eq_mul]
  rw [FinishRate.total_eq]
  calc
    _ ≤ ∑ i ∈ range N, fee i := Finset.sum_le_sum fun i hi => per i (Finset.mem_range.mp hi)
    _ ≤ ∑ i ∈ range (D+E), fee i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono full)
    _ = D*X + E*Y := by rw [Finset.sum_range_add,coldSum,hotSum]
    _ ≤ W L * X + W L * (2 * repetitions sch n) * Y :=
      Nat.add_le_add (Nat.mul_le_mul_right _ len) (Nat.mul_le_mul_right _ reps)
    _ = scheduleMass sch n L := by
      rw [scheduleMass,Nat.mul_add,Nat.add_mul]
      simp only [X,Y,mass,Nat.mul_assoc]

theorem Inventory.take (h : Inventory sch n L C N) (le : j ≤ N) : Inventory sch n L C j := by
  refine ⟨fun i hi => h.issued i (hi.trans_le le), Nat.le_trans ?_ h.weight⟩
  rw [FinishRate.total_eq,FinishRate.total_eq]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono le)

/-- The caller may release storage or reuse old scratch. The new cursor
is allowed to advance by at most the actual reservation plus g. -/
structure Layout (C : ℕ → Call) (F : ℕ → ℕ) (N P f g : ℕ) : Prop where
  site : ∀ i < N, (C i).pc.size ≤ P ∧ (C i).p.size ≤ P
  initial : (F 0).size ≤ f
  base : ∀ i < N, (C i).plan.free ≤ F i
  next : ∀ i < N, F (i+1) ≤ (C i).endAt + g

theorem Layout.take (h : Layout C F N P f g) (le : j ≤ N) : Layout C F j P f g :=
  ⟨fun i hi => h.site i (hi.trans_le le),h.initial,fun i hi => h.base i (hi.trans_le le),
    fun i hi => h.next i (hi.trans_le le)⟩

/-- Exact varying gaps can be used instead of a uniform numerical gap.
Only the supplied bit bound feeds the complexity envelope. -/
theorem layout_of_gaps {gap : ℕ → ℕ} (pc : ∀ i < N, (C i).pc.size ≤ P ∧ (C i).p.size ≤ P)
    (init : (F 0).size ≤ f) (base : ∀ i < N, (C i).plan.free ≤ F i)
    (step : ∀ i < N, F (i+1) ≤ (C i).endAt + gap i)
    (size : ∀ i < N, (gap i).size ≤ g) :
    Layout C F N P f (2^g-1) :=
  ⟨pc,init,base,fun i hi => (step i hi).trans (Nat.add_le_add_left
    (Nat.le_sub_one_of_lt (Nat.size_le.mp (size i hi))) _)⟩

theorem Layout.cursor (h : Layout C F N P f g) (hj : j ≤ N) :
    F j ≤ F 0 + ∑ i ∈ range j, (cells (C i).m (C i).n (C i).R (C i).K
      (C i).kept.length + g) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have go := h.next j hj
    rw [(C j).cursor.1] at go
    rw [Finset.sum_range_succ,← Nat.add_assoc]
    rw [Nat.add_assoc] at go
    exact go.trans (Nat.add_le_add_right ((h.base j hj).trans (ih (Nat.le_of_succ_le hj))) _)

structure Run (sch : Schedule) (n L P f g : ℕ) (C : ℕ → Call) (F : ℕ → ℕ) (N : ℕ) : Prop where
  inventory : Inventory sch n L C N
  layout : Layout C F N P f g

namespace Run

variable (h : Run sch n L P f g C F N)
include h

theorem take (le : j ≤ N) : Run sch n L P f g C F j :=
  ⟨h.inventory.take le,h.layout.take le⟩

theorem batch : FinishRate.Batch (tails C) F N (payloadBits n L (P+8)) g := by
  refine ⟨fun i hi => ?_,h.layout.base,h.layout.next⟩
  obtain ⟨d,rank⟩ := h.inventory.issued i hi
  rw [← rank]
  exact d.data.payload (shifted (h.layout.site i hi).1)

theorem bit_le :
    batchBits (payloadBits n L (P+8)) (F 0).size g.size (total (tails C) N).size ≤
      scheduleBits sch n L P f g.size := by
  have := Nat.size_le_size h.inventory.weight
  have := h.layout.initial
  rw [scheduleBits,Moves.bits_eq]
  unfold batchBits cellBits
  omega

theorem cursor (le : j ≤ N) : (F j).size ≤ scheduleBits sch n L P f g.size :=
  (h.batch.cursor_bits le).trans h.bit_le

theorem endpoint (hi : i < N) : (C i).endAt.size ≤ scheduleBits sch n L P f g.size :=
  (h.batch.endpoint_bits hi).trans h.bit_le

theorem small (hi : i < N) :
    let w := scheduleBits sch n L P f g.size
    Small (C i) w ∧ (C i).cap ≤ w := by
  intro w
  have b := h.batch.small hi
  have le := h.bit_le
  obtain ⟨data,rank⟩ := h.inventory.issued i hi
  have sz : W L ≤ w ∧ P ≤ w ∧ FinishRate.capLimit n L ≤ w := by
    unfold w scheduleBits batchBits payloadBits
    omega
  have cap : (C i).cap ≤ FinishRate.capLimit (C i).n L := data.data.cap
  rw [rank] at cap
  refine ⟨⟨?_,(h.layout.site i hi).2.trans sz.2.1,data.x.trans sz.1,data.y.trans sz.1⟩,
    cap.trans sz.2.2⟩
  exact ⟨b.rows.trans le,b.cols.trans le,b.wire.trans le,b.coords.trans le,b.roots.trans le,
    b.moves.trans le,b.cursor.trans le,b.cap.trans le,b.allowance.trans le,b.depth.trans le,
    b.num.trans le,b.den.trans le,b.site.trans le⟩

theorem price (hi : i < N) :
    (C i).price ≤ (C i).weight * unit (scheduleBits sch n L P f g.size) :=
  (h.small hi).1.price

theorem sum_price (le : j ≤ N) :
    (∑ i ∈ range j, (C i).price) ≤ total (tails C) j * unit (scheduleBits sch n L P f g.size) ∧
    total (tails C) j * unit (scheduleBits sch n L P f g.size) ≤ schedulePrice sch n L P f g.size := by
  refine ⟨?_,Nat.mul_le_mul_right _ (h.inventory.take le).weight⟩
  rw [FinishRate.total_eq,Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => h.price ((Finset.mem_range.mp hi).trans_le le)

end Run

#print axioms Scan.inventory
#print axioms layout_of_gaps
#print axioms Layout.cursor
#print axioms Run.small
#print axioms Run.endpoint
#print axioms Run.sum_price

end CVPRelease.FuelRate
