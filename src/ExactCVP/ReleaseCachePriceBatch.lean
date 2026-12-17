import ExactCVP.ReleaseCachePricePublic

/-!
# Accumulating just the spine and cache charges

The optional batch result allows two calls per returned record in total.
The caller accounts separately for any other high allocations. No work
performed by the remainder of the traversal is included in the sum.
-/

namespace CVPRelease.CachePrice

open LinftySVP.Algorithm (State Program bits)
open Spec (Basis)
open CVP.Parameters (Cost HasRate)
open GramCore (Data Column)
open PickScan (Fraction)
open LevelReuse (Cache)

def visits (b : ℕ) := 2*(b+1)
def batchRoom (b : ℕ) := spineRoom b + visits b * layerRoom b
def batchBits (b : ℕ) := cursorBits b + b + 1 + visits b * layerRoom b + 1
def batchFee (b : ℕ) := spineFee b + visits b * layerFee (batchBits b)

theorem visits_poly : Poly visits 1 := Poly.scale 2 (Poly.input.add (Poly.const 1))

theorem batchRoom_poly : Poly batchRoom 3 :=
  spineRoom_poly.add (visits_poly.mul layerRoom_poly)

theorem batchBits_poly : Poly batchBits 3 :=
  (((cursorBits_poly.add Poly.input).add (Poly.const 1)).add
    (visits_poly.mul layerRoom_poly)).add (Poly.const 1)

theorem batchFee_poly : Poly batchFee 28 :=
  spineFee_poly.add (visits_poly.mul (layerFee_poly.comp batchBits_poly))

theorem batch_rates {B : Cost} (hb : HasRate B 0) :
    HasRate (fun n L => batchFee (B n L)) 0 ∧
    HasRate (fun n L => batchRoom (B n L)) 0 ∧
    HasRate (fun n L => batchBits (B n L)) 0 :=
  ⟨batchFee_poly.rate hb,batchRoom_poly.rate hb,batchBits_poly.rate hb⟩

variable {m n a d L b k G : ℕ} {A : Basis m n} {q : ℚ} {C : Cache n}
    {p : Fraction} {P : Program} {s z : State} {front extra inc : Fin k → ℕ}

/-- The external contribution may be large. Only its bit length enters
the bound. The step inequality allows reclamation between calls. -/
structure Allocation (b G : ℕ) (front extra inc : Fin k → ℕ) : Prop where
  external : ∀ i, (extra i).size ≤ b
  start : ∀ i, i.val = 0 → front i ≤ G + extra i
  step : ∀ i j, j.val = i.val + 1 → front j + extra i ≤ front i + inc i + extra j

theorem Allocation.bound (path : Allocation b G front extra inc)
    (unit : ∀ i, inc i ≤ layerRoom b) (i : Fin k) :
    front i ≤ G + extra i + i.val * layerRoom b := by
  cases k
  · exact Fin.elim0 i
  induction i using Fin.induction with
  | zero => simpa using path.start 0 rfl
  | succ i ih =>
    have h := path.step i.castSucc i.succ rfl
    have := unit i.castSucc
    rw [Fin.val_castSucc] at ih
    rw [Fin.val_succ, Nat.succ_mul]
    omega

theorem Allocation.width (path : Allocation b G front extra inc)
    (first : G.size ≤ cursorBits b) (unit : ∀ i, inc i ≤ layerRoom b) (count : k ≤ visits b)
    (i : Fin k) :
    (front i).size ≤ batchBits b ∧ (front i + inc i).size ≤ batchBits b := by
  have next : front i + inc i ≤ G + extra i + visits b * layerRoom b := by
    have le := Nat.mul_le_mul_right (layerRoom b) (i.isLt.trans_le count)
    rw [Nat.succ_mul] at le
    have := path.bound unit i
    have := unit i
    omega
  have one : (G + extra i).size ≤ cursorBits b + b + 1 :=
    (Clear.bits_add_le ..).trans (Nat.add_le_add_right (Nat.add_le_add first (path.external i)) 1)
  have two : (G + extra i + visits b * layerRoom b).size ≤ batchBits b :=
    (Clear.bits_add_le ..).trans (Nat.add_le_add_right
      (Nat.add_le_add one (Setup.size_self _)) 1)
  have endp := (Nat.size_le_size next).trans two
  exact ⟨(Nat.size_le_size (Nat.le_add_right ..)).trans endp,endp⟩

/-- Sum of real clock differences and returned cursor differences, with
the one shared descent paid only once. Placements, dimensions, offsets,
signed sources and scales may all vary from one layer call to the next. -/
theorem SpineRun.batch (sp : SpineRun b a d L A q C p P s z) (hn : n ≤ b)
    (count : k ≤ 2 * (SpineRAM.readBackwards n z.mem).length)
    {M N offset : Fin k → ℕ} {X : ∀ i, Data (M i) (N i)} {y : ∀ i, Column (M i)}
    {D : Fin k → ℤ} {Q : Fin k → Program} {start stop : Fin k → State}
    (data : ∀ i, Sizes b (X i) (y i) (D i)) (code : ∀ i, (start i).pc.size ≤ b)
    (calls : ∀ i, LayerCache.Execution (Q i) (start i) (stop i) (front i)
      (X i) (y i) (D i) (offset i))
    (path : Allocation b (z.mem 217).toNat front extra
      (fun i => LayerCache.increment (M i) (N i) (offset i))) :
    (∀ i, (front i).size ≤ batchBits b ∧ bits ((stop i).mem 185) ≤ batchBits b) ∧
    SpineRAM.timeBound n (WindowStep.inputBits C p) (SpineRAM.address a d n L) +
      (∑ i, LayerCache.price (front i) (X i) (y i) (D i) (start i).pc) ≤ batchFee b ∧
    z.time - s.time + (∑ i, ((stop i).time - (start i).time)) ≤ batchFee b ∧
    (z.mem 217).toNat - d + (∑ i, (((stop i).mem 185).toNat - front i)) ≤ batchRoom b := by
  have num : k ≤ visits b := by
    rw [sp.backwards,SpineBudget.backwards_eq,List.length_reverse] at count
    exact count.trans (Nat.mul_le_mul_left 2
      ((Spine.length_plan ..).2.trans (Nat.succ_le_succ hn)))
  have unit (i) := increment_le (data i).rows (data i).rank (offset i)
  have first : (z.mem 217).toNat.size ≤ cursorBits b := by
    have width := sp.bitsOut
    rw [sp.cursor,Setup.bits_nat] at width
    rw [sp.cursor,Int.toNat_natCast]
    exact width
  have width := path.width first unit num
  have le : b ≤ batchBits b := by unfold batchBits; omega
  have fee (i) := ((data i).mono le).price (width i).1 ((code i).trans le)
  refine ⟨fun i => ⟨(width i).1,?_⟩,Nat.add_le_add sp.bound (JoinEnvelope.sum_le num fee),
    Nat.add_le_add (Nat.sub_le_iff_le_add'.mpr sp.paid.time) (JoinEnvelope.sum_le num ?_),
    Nat.add_le_add sp.advance.2 (JoinEnvelope.sum_le num ?_)⟩
  · rw [(calls i).result.ports.cursor,Setup.bits_nat,LayerCache.affine]
    exact (width i).2
  · intro i
    exact (Nat.sub_le_iff_le_add'.mpr (calls i).paid.cost).trans (fee i)
  · intro i
    rw [(calls i).result.ports.cursor,Int.toNat_natCast,LayerCache.affine,Nat.add_sub_cancel_left]
    exact unit i

#print axioms batchRoom_poly
#print axioms batchFee_poly
#print axioms batch_rates
#print axioms SpineRun.batch

end CVPRelease.CachePrice
