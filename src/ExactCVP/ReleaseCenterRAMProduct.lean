import ExactCVP.ReleaseCenterRAMData

/-! # First pass and shared addressing code -/

namespace CVPRelease.CenterRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open CVPBase.Distance (clear)

variable {n H Y row vec i : ℕ} {a : ℚ} {f : Fin n → ℚ} {x : Fin n → ℤ}
  {W : Window} {m u : Memory}

structure Cursor (row vec : ℕ) (a : ℚ) (f : Fin n → ℚ) (x : Fin n → ℤ)
    (i : ℕ) (m : Memory) : Prop where
  data : Resident m row vec a f x
  counter : m 22 = (i : ℤ)
  one : m 23 = 1

structure Product (row vec : ℕ) (a : ℚ) (f : Fin n → ℚ) (x : Fin n → ℤ)
    (i : ℕ) (m : Memory) : Prop extends Cursor row vec a f x i m where
  den : m 21 = (prodAt a f i : ℤ)

theorem Cursor.transfer (b : Bounds W row vec a f x H Y) (c : Cursor row vec a f x i m) :
    Cursor row vec a f x i (m.update ctl 1) := by
  have fr := SameOutside.update_singleton m ctl 1
  exact ⟨c.data.scan b (fr.mono (Finset.singleton_subset_iff.mpr scan_control)),
    (fr 22 (by decide)).trans c.counter, (fr 23 (by decide)).trans c.one⟩

theorem Product.transfer (b : Bounds W row vec a f x H Y) (c : Product row vec a f x i m) :
    Product row vec a f x i (m.update ctl 1) :=
  ⟨c.toCursor.transfer b, ((SameOutside.update_singleton m ctl 1) 21 (by decide)).trans c.den⟩

theorem Bounds.one (b : Bounds W row vec a f x H Y) : bits (1 : ℤ) ≤ (W.env 0).width :=
  width_pos.trans b.word

theorem addrWord {i : ℕ} (hi : i ≤ W.hi) : addressBits i ≤ (W.env 0).width :=
  address_word hi

theorem begin_run (b : Bounds W row vec a f x H Y) (h : Resident m row vec a f x) :
    Runs W (block beginOps) m 6 scanWrites (Product row vec a f x n) := by
  have high := b.high
  have sep : ∀ {l : ℕ}, l ≤ 40 → row ≠ l := by intro l hl; omega
  have wr : writesIn scanWrites beginOps m := by
    simp [beginOps, writesIn, LinftySVP.Algorithm.Structured.Op.writeAddress, Named.Op.lower, mem_scan]
  refine Runs.block beginOps ?_ wr ⟨⟨h.scan b (evalBlock_frame wr), ?_, ?_⟩, ?_⟩
  · have room := b.room
    have lim := b.endRow
    have base := addrWord (W := W) (show row ≤ W.hi by omega)
    have ptr : bits ((row : ℤ) + 1) ≤ (W.env 0).width := address_word (i := row+1) (by omega)
    have den : addressBits a.den ≤ (W.env 0).width := b.offset.size.2.trans b.fieldWord
    have one : 1 ≤ (W.env 0).width := b.one
    simp (disch := decide) [sep, beginOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, h.base, h.count, h.den, base, ptr,
      addrWord b.len]
    omega
  all_goals simp (disch := decide) [sep, beginOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply,
    h.base, h.count, h.den, prod_start]

/-- Both loops compute exactly the address of the next coefficient denominator.
Neither accumulator is touched by these three instructions. -/
theorem index_run (b : Bounds W row vec a f x H Y) (j : Fin n)
    (c : Cursor row vec a f x (j.val+1) m) :
    Runs W (block indexOps) m 3 scanWrites (fun u =>
      Cursor row vec a f x (j.val+1) u ∧ u 24 = ((slot row j.val+1 : ℕ) : ℤ) ∧
      u 20 = m 20 ∧ u 21 = m 21) := by
  have wr : writesIn scanWrites indexOps m := by
    simp [indexOps, writesIn, LinftySVP.Algorithm.Structured.Op.writeAddress, Named.Op.lower, mem_scan]
  refine Runs.block indexOps ?_ wr ⟨⟨c.data.scan b (evalBlock_frame wr), ?_, ?_⟩, ?_, ?_, ?_⟩
  · have room := b.room
    have lim := b.addr j
    unfold slot at lim
    have base := addrWord (W := W) (show row ≤ W.hi by omega)
    have cnt := address_word (w := W) (show j.val+1 ≤ W.hi by omega)
    have twice := address_word (w := W) (show j.val+1 + (j.val+1) ≤ W.hi by omega)
    have ptr := address_word (w := W) (show row + (j.val+1 + (j.val+1)) ≤ W.hi by omega)
    simp at cnt twice ptr
    have one : 1 ≤ (W.env 0).width := b.one
    simp [indexOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, c.data.base, c.counter, c.one]
    omega
  all_goals simp [indexOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply,
    c.data.base, c.counter, c.one, slot]

theorem factor_run (b : Bounds W row vec a f x H Y) (j : Fin n)
    (c : Product row vec a f x (j.val+1) m) (ptr : m 24 = ((slot row j.val+1 : ℕ) : ℤ)) :
    Runs W (block factorOps) m 3 scanWrites (Product row vec a f x j.val) := by
  have wr : writesIn scanWrites factorOps m := by
    simp [factorOps, writesIn, LinftySVP.Algorithm.Structured.Op.writeAddress, Named.Op.lower, mem_scan]
  refine Runs.block factorOps ?_ wr ⟨⟨c.data.scan b (evalBlock_frame wr), ?_, ?_⟩, ?_⟩
  · have room := b.room
    have lim := b.addr j
    have hp := address_word lim.le
    have rem := address_word (w := W) (show j.val + 1 ≤ W.hi from j.isLt.trans_le b.len)
    have den : addressBits (f j).den ≤ (W.env 0).width := (b.fields j).size.2.trans b.fieldWord
    have acc : addressBits (prodAt a f (j.val+1)) ≤ (W.env 0).width := b.prodWord _
    simp at hp rem
    have one : 1 ≤ (W.env 0).width := b.one
    simp [factorOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, ptr, c.data.dens, c.den, c.one,
      c.counter, acc, den]
    omega
  all_goals simp [factorOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, ptr,
    c.data.dens, c.den, c.one, c.counter, prod_step j]

theorem den_round (b : Bounds W row vec a f x H Y) (j : Fin n)
    (c : Product row vec a f x (j.val+1) m) :
    Runs W denBody m 6 scanWrites (Product row vec a f x j.val) :=
  (index_run b j c.toCursor).seq_same fun _ _ h =>
    factor_run b j ⟨h.1, h.2.2.2.trans c.den⟩ h.2.1

theorem den_run (b : Bounds W row vec a f x H Y) (h : Resident m row vec a f x) :
    Runs W (.seq (block beginOps) denLoop) m (6 + (n*(6+3)+3)) scanWrites
      (fun u => Cursor row vec a f x 0 u ∧ u 21 = (dotDen a f : ℤ)) := by
  apply (begin_run b h).seq_same
  intro u _ init
  have loop := Runs.countdown (r := r[22]) (body := denBody) (ticks := 6)
    (I := Product row vec a f x) b.room scan_control b.len init
    (fun _ _ c => c.counter) (fun _ _ c => c.transfer b)
    (fun j _ hj c => den_round b ⟨j, hj⟩ c)
  exact loop.result fun _ _ c => ⟨c.toCursor, by rw [c.den, prod_end]⟩

#print axioms den_run

end CVPRelease.CenterRAM

