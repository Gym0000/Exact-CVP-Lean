import ExactCVP.ReleaseRouteTapeGroup

/-! # A complete digit, including its side

The first load saves the side in 24. The group loop's frame preserves
that register while it appends the high p bits of the digit.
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

variable {W : Window} {m : Mem} {q p a j : ℕ} {R : Finset ℕ}

structure DigitCursor (m : Mem) (q a j : ℕ) : Prop where
  ptr : m 20 = (q : ℤ)
  acc : m 21 = (a : ℤ)
  count : m 25 = (j : ℤ)

theorem DigitCursor.control (c : DigitCursor m q a j) :
    DigitCursor (m.update ctl 1) q a j := by
  constructor <;> simp [Finsupp.update_apply, show ctl = 256 from rfl, c.ptr, c.acc, c.count]

theorem side_exact {b : Bool} (lo : 256 < q) (hi : q < W.hi) (bound : p ≤ W.hi)
    (one : m 26 = 1) (width : m 202 = (p : ℤ)) (c : DigitCursor m (q+1) a j)
    (tag : m q = Pilot.B.tag b) (addr : q ∈ R) :
    ∃ v, Checked W (block sideOps) m v 4 digitWrites R ∧
      Cursor v q a p ∧ v 24 = (b.toNat : ℤ) ∧ v 25 = (j : ℤ) := by
  have ne : q ≠ 20 := by omega
  have w₁ : wordBits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wq : wordBits ((q : ℤ) + 1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]; exact address_word hi
  have wptr : addrBits q ≤ (W.env 0).width := address_word hi.le
  have wp : addrBits p ≤ (W.env 0).width := address_word bound
  have safe : safeBlock W sideOps m := by
    simp [sideOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval,
      memoryAddresses, operands, Finsupp.update_apply, c.ptr, one, width, ne,
      tag, tag_width (lo.trans hi), w₁, wq, wptr, wp]
    omega
  have wr : writesIn digitWrites sideOps m := by
    simp [sideOps, writesIn, Named.Op.lower, opWrite, digitWrites]
  have rd : readsIn (allowed R) sideOps m := by
    simp [sideOps, readsIn, Reads, sources, Named.Op.lower, opInstr, opEval,
      Finsupp.update_apply, c.ptr, one, mem_allowed, addr]
  refine ⟨_, Checked.ops _ safe wr rd, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals simp [sideOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
    c.ptr, one, c.acc, c.count, width, ne, tag, Draw.tag_sub_one]

theorem finish_exact {b : Bool} (room : 256 < W.hi) (bound : j < W.hi)
    (wide : a.size+1 ≤ (W.env 0).width) (one : m 26 = 1) (c : Cursor m q a 0)
    (side : m 24 = (b.toNat : ℤ)) (count : m 25 = (↑(j+1 : ℕ) : ℤ)) :
    ∃ v, Checked W (block finishOps) m v 3 digitWrites R ∧
      DigitCursor v q (2*a + b.toNat) j := by
  have w₁ : wordBits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wj : wordBits ((j : ℤ) + 1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]; exact address_word bound
  have wa : addrBits a ≤ (W.env 0).width := by change a.size ≤ _; omega
  have wb : addrBits b.toNat ≤ (W.env 0).width := address_word (b.toNat_le.trans (by omega))
  have safe : safeBlock W finishOps m := by
    simp [finishOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval,
      memoryAddresses, operands, Finsupp.update_apply, one, c.acc, count, side,
      w₁, wj, wa, wb, double_width wide]
    omega
  have wr : writesIn digitWrites finishOps m := by
    simp [finishOps, writesIn, Named.Op.lower, opWrite, digitWrites]
  have rd : readsIn (allowed R) finishOps m := by
    simp [finishOps, readsIn, Reads, sources, Named.Op.lower, opInstr, mem_allowed]
  refine ⟨_, Checked.ops _ safe wr rd, ?_⟩
  constructor <;> simp [finishOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
    c.ptr, one, c.acc, count, side, two_mul]

/-- One outer digit consumes exactly the addressed block. Its contribution
is the group doubled plus the side, with radix twice the group count. -/
theorem digit_exact {t : Bits (p+1)} (lo : 256 < q) (hi : q+(p+1) ≤ W.hi)
    (bound : j < W.hi) (wide : a.size+(p+1) ≤ (W.env 0).width)
    (one : m 26 = 1) (width : m 202 = (p : ℤ)) (c : DigitCursor m (q+(p+1)) a (j+1))
    (tags : Resident m q t) (rd : rg q (p+1) ⊆ R) :
    ∃ v, Checked W digitText m v (digitTicks p) digitWrites R ∧
      DigitCursor v q (digitValue t a) j := by
  have room : 256 < W.hi := by omega
  have addr : q+p ∈ R := rd (mem_rg.mpr ⟨by omega, by omega⟩)
  obtain ⟨s, start, cur, side, count⟩ :=
    side_exact (q := q+p) (by omega) (by omega : q+p < W.hi) (by omega : p ≤ W.hi)
      one width c (tags (Fin.last p)) addr
  have one' := (start.frame 26 (by decide)).trans one
  have low : Resident s q (cut 1 p t).2 := by
    intro i
    exact (start.frame _ (by simp only [digitWrites, Finset.mem_insert, mem_rg]; omega)).trans
      (tags (Fin.castAdd 1 i))
  obtain ⟨v, scan, done⟩ := group_exact lo (by omega : q+p ≤ W.hi) (by omega) one' cur low
    ((rg_mono (Nat.le_succ p)).trans rd)
  have fit := group_size (cut 1 p t).2 a
  obtain ⟨z, last, out⟩ := finish_exact (R := R) room bound (by omega)
    ((scan.frame 26 (by decide)).trans one') done
    ((scan.frame 24 (by decide)).trans side) ((scan.frame 25 (by decide)).trans count)
  rw [digit_step]
  exact ⟨z, start.seq ((scan.mono group_sub (Finset.Subset.refl _)).seq last), out⟩

#print axioms digit_exact

end CVPRelease.RouteTape
