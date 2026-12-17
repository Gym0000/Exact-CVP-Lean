import ExactCVP.ReleaseSpillTrace
import ExactCVP.ReleaseSpillSandwich

/-!
# Exact clock formula and a linear bit bound

The direct registers cost at most eight address bits each. The offset is
also at most eight bits by distinctness. Only the pointer, the effective
address and the transferred word can require a larger charge.
-/

namespace CVPRelease.Spill

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {d : Direction} {h g r : Reg} {rs : List Reg} {p k w n : ℕ}
  {m : Memory} {H : Program} {s a b t : State}

/-- One literal, one addition, one transfer. Four occurrences of the
five-bit temporary and three instruction overheads account for 23. -/
def slotCost (h r : Reg) (p k : ℕ) (z : ℤ) : ℕ :=
  23 + addressBits h.val + addressBits r.val + addressBits p +
    2*addressBits k + addressBits (p+k) + bits z

theorem piece_charge (high : 258 ≤ p) (ptr : m h.val = (p : ℤ))
    (ne : r.val ≠ (scratch h).val) (d : Direction) (k : ℕ) :
    Clear.blockCharge (piece d h r k) m = slotCost h r p k (m (src d r (p+k))) := by
  have hp := ptr_ne h
  have sep : p+k ≠ (scratch h).val := by omega
  have addr : ((p : ℤ)+k).toNat = p+k := by omega
  have tmp : addressBits (scratch h).val = 5 := by
    rcases scratch_range h with e | e <;> rw [e] <;> rfl
  cases d <;>
    simp [piece, transfer, src, Clear.blockCharge, Named.Op.lower, Op.instruction,
      Op.eval, instructionCost, FasterSVP.RAM.Instr.cost, Finsupp.update_apply, hp,
      ptr, addr, ne, sep, slotCost] <;>
    rw [← Nat.cast_add] <;>
    simp only [addressBits, bits, FasterSVP.RAM.bits, FasterSVP.RAM.bitsN,
      Int.natAbs_natCast] at tmp ⊢ <;> omega

/-- An exact sum over the original words, free of intermediate memories. -/
theorem charge_from (ok : Valid h rs) (high : 258 ≤ p) (ptr : m h.val = (p : ℤ))
    (d : Direction) (k : ℕ) :
    Clear.blockCharge (ops d h k rs) m =
      ∑ i : Fin rs.length, slotCost h rs[i.val] p (k+i.val)
        (m (src d rs[i.val] (p+k+i.val))) := by
  induction rs generalizing k m with
  | nil => simp [ops, Clear.blockCharge]
  | cons r rs ih =>
    obtain ⟨base, rest⟩ := head_effect ok high ptr d k
    have split (f : Fin (r :: rs).length → ℕ) :
        ∑ i, f i = f ⟨0, by simp⟩ + ∑ i : Fin rs.length, f i.succ :=
      Fin.sum_univ_succ (n := rs.length) f
    rw [ops, Verdict.charge_append, piece_charge high ptr (ok.ne List.mem_cons_self),
      ih ok.tail base, split]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [rest i.val i.isLt]
    simp only [Fin.val_succ, List.getElem_cons_succ, show k+1+i.val = k+i.val.succ by omega]

theorem Return.exact_time (q : Return H d h p rs w s t) :
    t.time = s.time + ∑ i : Fin rs.length, slotCost h rs[i.val] p i.val
      (s.mem (src d rs[i.val] (p+i.val))) := by
  rw [q.clock, bill, charge_from q.valid q.high q.input]
  simp only [Nat.zero_add, Nat.add_zero]

theorem Valid.length_le (ok : Valid h rs) : rs.length ≤ 256 := by
  simpa only [Reg, Fintype.card_fin] using ok.1.length_le_card

theorem reg_width {a : ℕ} (ha : a < 256) : addressBits a ≤ 8 :=
  Nat.size_le.mpr ha

theorem slotCost_le (h r : Reg) (high : 258 ≤ p) (small : k < 256)
    {z : ℤ} (fit : bits z ≤ w) :
    slotCost h r p k z ≤ 56 + 2 * addressBits p + w := by
  have hh := reg_width h.isLt
  have hr := reg_width r.isLt
  have hk := reg_width small
  have eff : addressBits (p+k) ≤ addressBits p + 1 := by
    rw [← Address.cast_bits, Nat.cast_add]
    exact bits_add_bound _ _ le_rfl (Nat.size_le_size (show k ≤ p by omega))
  unfold slotCost
  omega

/-- This sharper bound needs only the base address, even when the
surrounding code is arbitrarily long. -/
theorem Return.linear_time (q : Return H d h p rs w s t) :
    t.time ≤ s.time + rs.length * (56 + 2 * addressBits p + w) := by
  rw [q.exact_time]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin rs.length, (56 + 2 * addressBits p + w) :=
      Finset.sum_le_sum fun i _ =>
        slotCost_le _ _ q.high (i.isLt.trans_le q.valid.length_le) (q.fits i.val i.isLt)
    _ = _ := by simp

theorem Sandwich.linear_time (x : Sandwich H h g p rs w n s a b t) :
    t.time ≤ s.time + (b.time-a.time) + 2 * (rs.length * (56 + 2 * addressBits p + w)) := by
  have := x.save.linear_time
  have := x.restore.linear_time
  omega

/-- A matched save and reload pay the same price when using the same
pointer register. Arbitrary clobbering of the low words is immaterial. -/
theorem Sandwich.equal_charge (x : Sandwich H h h p rs w n s a b t) :
    t.time - b.time = a.time - s.time := by
  rw [x.save.exact_time, x.restore.exact_time, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [src, src, x.kept i.val i.isLt, x.save.saved i.val i.isLt]

#print axioms piece_charge
#print axioms Return.exact_time
#print axioms Return.linear_time
#print axioms Sandwich.linear_time
#print axioms Sandwich.equal_charge

end CVPRelease.Spill
