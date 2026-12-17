import ExactCVP.ReleaseRouteTapeArithmetic

/-! # Physical little-endian group scan

Reading from the right permits the high part already in register 21 to
remain in place. The proof descends on the actual remaining bit count.
-/

namespace CVPRelease.RouteTape

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open TapeRAM (Resident Reads readsIn sources Accesses)
open Front (Bits cut number readDigit readRecord readList recordBits recordBits_eq)
open LinftySVP.Algorithm.Structured.Op renaming instruction → opInstr, eval → opEval,
  writeAddress → opWrite
open LinftySVP.Algorithm renaming bits → wordBits, addressBits → addrBits, Memory → Mem

variable {W : Window} {m v : Mem} {q p a j : ℕ} {R : Finset ℕ}

structure Cursor (m : Mem) (q a j : ℕ) : Prop where
  ptr : m 20 = (q : ℤ)
  acc : m 21 = (a : ℤ)
  count : m 22 = (j : ℤ)

theorem Cursor.control (c : Cursor m q a j) : Cursor (m.update ctl 1) q a j := by
  constructor <;> simp [Finsupp.update_apply, show ctl = 256 from rfl, c.ptr, c.acc, c.count]

theorem tag_width (room : 256 < W.hi) (b : Bool) :
    wordBits (Pilot.B.tag b) ≤ (W.env 0).width := by
  cases b
  · exact address_word (i := 1) (by omega)
  · exact address_word (i := 2) (by omega)

theorem double_width (wide : a.size + 1 ≤ (W.env 0).width) :
    wordBits ((a : ℤ) + a) ≤ (W.env 0).width := by
  rw [← Nat.cast_add, ← two_mul]
  change (2*a).size ≤ _
  simpa only [Bool.toNat_false, Nat.add_zero] using (push_size a false).trans wide

/-- One iteration. The address and the decoded tag are both charged as
operands, and the old contents of the temporary do not occur in the input. -/
theorem bit_exact {b : Bool} (lo : 256 < q) (hi : q < W.hi) (bound : j < W.hi)
    (wide : a.size+1 ≤ (W.env 0).width) (one : m 26 = 1)
    (c : Cursor m (q+1) a (j+1)) (tag : m q = Pilot.B.tag b) (addr : q ∈ R) :
    ∃ v, Checked W (block bitOps) m v 6 groupWrites R ∧
      Cursor v q (2*a + b.toNat) j := by
  have ne : q ≠ 20 := by omega
  have w₁ : wordBits (1 : ℤ) ≤ (W.env 0).width :=
    address_word (i := 1) (by omega)
  have wq : wordBits ((q : ℤ) + 1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]; exact address_word hi
  have wj : wordBits ((j : ℤ) + 1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]; exact address_word bound
  have wa : addrBits a ≤ (W.env 0).width := by
    change a.size ≤ _; omega
  have wptr : addrBits q ≤ (W.env 0).width := address_word hi.le
  have wb : addrBits b.toNat ≤ (W.env 0).width :=
    address_word (b.toNat_le.trans (by omega))
  have safe : safeBlock W bitOps m := by
    simp [bitOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval,
      memoryAddresses, operands, Finsupp.update_apply,
      c.ptr, one, c.acc, c.count, ne, tag, Draw.tag_sub_one, tag_width (lo.trans hi),
      w₁, wq, wj, wa, wb, wptr, double_width wide]
    omega
  have wr : writesIn groupWrites bitOps m := by
    simp [bitOps, writesIn, Named.Op.lower, opWrite, groupWrites]
  have rd : readsIn (allowed R) bitOps m := by
    simp [bitOps, readsIn, Reads, sources, Named.Op.lower, opInstr,
      opEval, Finsupp.update_apply, c.ptr, one, mem_allowed, addr]
  refine ⟨_, Checked.ops _ safe wr rd, ?_⟩
  constructor <;> simp [bitOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
    c.ptr, one, c.acc, c.count, ne, tag, Draw.tag_sub_one, two_mul]

/-- The loop does exactly p loads. The zero case only tests and exits. -/
theorem group_exact {t : Bits p} (lo : 256 < q) (hi : q+p ≤ W.hi)
    (wide : a.size+p ≤ (W.env 0).width) (one : m 26 = 1)
    (c : Cursor m (q+p) a p) (tags : Resident m q t) (rd : rg q p ⊆ R) :
    ∃ v, Checked W groupText m v (groupTicks p) groupWrites R ∧
      Cursor v q (groupValue t a) 0 := by
  have ctrl : ctl ∈ groupWrites := by decide
  induction p generalizing m a with
  | zero =>
    have off : m 22 = 0 := by simpa using c.count
    refine ⟨_, Checked.done (r := 22) (by omega) ctrl off, ?_⟩
    simpa [groupValue, number] using c.control
  | succ p ih =>
    have h : q+p < W.hi := by omega
    have addr : q+p ∈ R := rd (mem_rg.mpr ⟨by omega, by omega⟩)
    obtain ⟨v, step, next⟩ := bit_exact (q := q+p) (by omega) h (by omega : p < W.hi)
      (by omega : a.size+1 ≤ (W.env 0).width) one c (tags (Fin.last p)) addr
    have fr := step.frame.update ctrl 1
    have one' := (fr 26 (by decide)).trans one
    have remain : Resident (v.update ctl 1) q (fun i : Fin p => t i.castSucc) := by
      intro i
      exact (fr _ (by simp only [groupWrites, Finset.mem_insert, mem_rg]; omega)).trans
        (tags i.castSucc)
    have small := push_size a (t (Fin.last p))
    obtain ⟨z, tail, done⟩ := ih h.le (by omega) one' next.control remain
      ((rg_mono (Nat.le_succ p)).trans rd)
    rw [group_step, show groupTicks (p+1) = 1+6+2+groupTicks p by unfold groupTicks; omega]
    exact ⟨z, Checked.more (r := 22) (by omega) ctrl c.count (by omega : p < W.hi) step tail, done⟩

#print axioms bit_exact
#print axioms group_exact

end CVPRelease.RouteTape
