import ExactCVP.ReleaseRectEnvelopeFactor

/-! # One price for all paid rectangles and all placements within a PC width -/
namespace CVPRelease.RectEnvelope

open CVP.Parameters (Schedule Cost HasRate block)
open LinftySVP.Algorithm (Program)
open GroupSlice (magnitudeBits magnitudeBits_eq)
open LinkRate (const_rate scale_rate mul_zero_rate rank_rate)
open VoteRate (power_rate)
open RectSetup (Bank rowWidth coeffWidth addrWidth sizeBound)

variable {n m a b v q g w P F U K pc : ℕ} {c : Schedule} {p : Bank} {Z : Program}
  {C : Twice.Cleared m n} {R : Twice.Tables n a b v} {D : RecoverRows.Arrays n a b q}
  {h : Spec.Coeff n}

/-- P and F are bit bounds on the PC and current free pointer. The
offset 1008 + 16*len is the exact distance to the recovery entry. -/
def address (n m P F len : ℕ) :=
  F + 4*n + m + P + magnitudeBits (1008 + 16*len) + 50

structure Addresses (p : Bank) (n a b v m q pc : ℕ) (Z : Program) (A : ℕ) : Prop where
  setup : addrWidth p n a b v m pc ≤ A
  sizes : sizeBound p n a b v m ≤ A
  loop : (pc+38+24).size ≤ A
  visit : (pc+38+24+8).size ≤ A
  stop : (Rectangle.stop (pc+38+24) Z).size ≤ A
  recover : (p.free+n).size + q.size + v.size + (RecoverRows.entry (pc+38) Z).size + 7 ≤ A

theorem addresses (counts : Counts c n a b v q) (site : pc.size ≤ P)
    (free : p.free.size ≤ F) (Z : Program) :
    Addresses p n a b v m q pc Z (address n m P F Z.length) := by
  have bit {u : ℕ} (le : u ≤ Meter.limit c n) :=
    (Nat.size_le_size le).trans (count_size c n)
  have ha := bit counts.mid
  have hb := bit counts.diff
  have hv := bit counts.other
  have hq := bit counts.source
  have hm : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
  have hn : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have pad := WalkFinish.sum_size p.free n
  have side : block n ≤ n := Nat.div_le_self ..
  have ceiling : (RectSetup.ceiling p n a b v m).size ≤ F + n + m + 10 := by
    simp only [RectSetup.ceiling, Incumbent.max_size]
    omega
  have entry : RecoverRows.entry (pc+38) Z = pc + (1008 + 16*Z.length) := by
    rw [RecoverRows.entry, Rectangle.length]
    omega
  have code := WalkFinish.sum_size pc (1008 + 16*Z.length)
  have label (j : ℕ) (le : j ≤ pc + (1008 + 16*Z.length)) :=
    (Nat.size_le_size le).trans code
  simp only [address, magnitudeBits_eq]
  constructor
  · rw [RectSetup.addrWidth_eq]
    omega
  · rw [sizeBound, magnitudeBits_eq]
    omega
  · exact (label _ (by omega)).trans (by omega)
  · exact (label _ (by omega)).trans (by omega)
  · exact (label _ (by unfold Rectangle.stop; omega)).trans (by omega)
  · rw [entry]
    omega

/-- A local coefficient at a given frontier width. Only `search` will
be repeated in the sharper, unabsorbed bound. -/
def localUnit (K : ℕ) (Z : Program) (n m g w P F : ℕ) :=
  let A := address n m P F Z.length
  RectSetup.polynomial n A + RecoverRows.overhead w A n +
    search K (projected n g w) n m A Z.length

/-- The same integer is used at every online visit. U is the bit length
allowance at the start of the traversal, before the first reservation. -/
def Unit (c : Schedule) (K : ℕ) (Z : Program) (n m g w P U : ℕ) :=
  localUnit K Z n m g w P (cursorBits c n m g w U)

theorem address_rate {M P F : Cost} (len : ℕ) (hm : HasRate M 0)
    (hp : HasRate P 0) (hf : HasRate F 0) :
    HasRate (fun n j => address n (M n j) (P n j) (F n j) len) 0 :=
  ((((hf.add (scale_rate 4 rank_rate)).add hm).add hp).add
    (const_rate (magnitudeBits (1008 + 16*len)))).add (const_rate 50)

theorem setup_rate {A : Cost} (ha : HasRate A 0) :
    HasRate (fun n j => RectSetup.polynomial n (A n j)) 0 :=
  mul_zero_rate (((const_rate 1).add (scale_rate 3 ha)).add
    (power_rate ((rank_rate.add ha).add (const_rate 3)) 2))
      ((const_rate 33).add (scale_rate 6 rank_rate))

theorem recover_rate {W A : Cost} (hw : HasRate W 0) (ha : HasRate A 0) :
    HasRate (fun n j => RecoverRows.overhead (W n j) (A n j) n) 0 :=
  mul_zero_rate (((const_rate 1).add (scale_rate 3 ha)).add
    (power_rate ((hw.add ha).add (const_rate 6)) 2))
      (scale_rate 39 (rank_rate.add (const_rate 1)))

theorem localUnit_rate (K : ℕ) (Z : Program) {M G W P F : Cost}
    (hm : HasRate M 0) (hg : HasRate G 0) (hw : HasRate W 0)
    (hp : HasRate P 0) (hf : HasRate F 0) :
    HasRate (fun n j => localUnit K Z n (M n j) (G n j) (W n j) (P n j) (F n j)) 0 := by
  have ha := address_rate Z.length hm hp hf
  exact ((setup_rate ha).add (recover_rate hw ha)).add
    (search_rate K Z.length (projected_rate hg hw) hm ha)

theorem unit_rate (c : Schedule) (K : ℕ) (Z : Program) {M G W P U : Cost}
    (hm : HasRate M 0) (hg : HasRate G 0) (hw : HasRate W 0)
    (hp : HasRate P 0) (hu : HasRate U 0) :
    HasRate (fun n j => Unit c K Z n (M n j) (G n j) (W n j) (P n j) (U n j)) 0 :=
  localUnit_rate K Z hm hg hw hp (cursorBits_rate c hm hg hw hu)

/-- The setup and recovery occur exactly once. The middle factor pays
for the real schedule with a potentially different last partial block
on each axis. No admissibility of the price is needed for this inequality. -/
theorem bill_split {r t : ℕ} (counts : Counts c n a b v q)
    (site : pc.size ≤ P) (free : p.free.size ≤ F)
    (rows : r ≤ projected n g w) (coeff : t ≤ w) (K : ℕ) (Z : Program) :
    let A := address n m P F Z.length
    RectSetup.bill c K p n a b v m q r t pc Z ≤
      RectSetup.polynomial n A + RecoverRows.overhead w A n +
        search K (projected n g w) n m A Z.length * debit c n v a b := by
  intro A
  have loc := addresses (m := m) counts site free Z
  have setup : RectSetup.fee p n a b v m pc ≤ RectSetup.polynomial n A := by
    have le : addrWidth p n a b v m pc ≤ A := loc.setup
    simp only [RectSetup.fee, RectSetup.polynomial, RectSetup.unitBound, Nat.pow_eq]
    gcongr
  have endFee : RecoverRows.overhead t
      ((p.free+n).size + q.size + v.size + (RecoverRows.entry (pc+38) Z).size + 7) n ≤
      RecoverRows.overhead w A n := by
    have le := loc.recover
    simp only [RecoverRows.overhead, RecoverRows.unitCost, Nat.pow_eq]
    gcongr
  have mid := factor_le (K := K) (n := n) (m := m) rows loc.sizes loc.loop loc.visit loc.stop
  simp only [RectSetup.bill, schedule_eq, debit_eq]
  rw [Nat.add_comm (_ * _) (RecoverRows.overhead ..), ← Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add setup endFee) (Nat.mul_le_mul_right _ mid)

theorem bill_le {r t : ℕ} (counts : Counts c n a b v q)
    (site : pc.size ≤ P) (free : p.free.size ≤ F)
    (rows : r ≤ projected n g w) (coeff : t ≤ w) (K : ℕ) (Z : Program) :
    RectSetup.bill c K p n a b v m q r t pc Z ≤
      (1 + Meter.tile c n * TileCount.volume n v (a,b)) * localUnit K Z n m g w P F := by
  refine (bill_split counts site free rows coeff K Z).trans ?_
  rw [← debit_eq, Nat.add_mul, Nat.one_mul, Nat.mul_comm (debit ..)]
  exact Nat.add_le_add (Nat.le_add_right ..) (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

/-- The price on the concrete inputs of `RectSetup.Complete`. -/
theorem limit_le (counts : Counts c n a b v q) (data : C.Bounded g)
    (words : RecoverRows.Width D R h w) (ids : RecoverRows.Represents D R)
    (site : pc.size ≤ P) (free : p.free.size ≤ cursorBits c n m g w U) (K : ℕ) (Z : Program) :
    RectSetup.limit c K Z pc p C D R h ≤
      (1 + Meter.tile c n * TileCount.volume n v (a,b)) * Unit c K Z n m g w P U := by
  obtain ⟨rows, coeff⟩ := widths data ids words
  exact bill_le counts site free rows coeff K Z

#print axioms address
#print axioms localUnit
#print axioms Unit
#print axioms addresses
#print axioms address_rate
#print axioms setup_rate
#print axioms recover_rate
#print axioms localUnit_rate
#print axioms unit_rate
#print axioms bill_split
#print axioms bill_le
#print axioms limit_le

end CVPRelease.RectEnvelope
