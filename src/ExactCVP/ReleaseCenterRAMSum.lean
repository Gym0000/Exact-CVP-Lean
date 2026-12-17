import ExactCVP.ReleaseCenterRAMProduct

/-! # Clearing rational fields and accumulating signed integer products -/

namespace CVPRelease.CenterRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open CVPBase.Distance (clear)

variable {n H Y row vec i : ℕ} {a : ℚ} {f : Fin n → ℚ} {x : Fin n → ℤ}
  {W : Window} {m u : Memory}

structure Partial (row vec : ℕ) (a : ℚ) (f : Fin n → ℚ) (x : Fin n → ℤ)
    (i : ℕ) (m : Memory) : Prop extends Cursor row vec a f x i m where
  den : m 21 = (dotDen a f : ℤ)
  acc : m 20 = sumAt a f x i

theorem Partial.transfer (b : Bounds W row vec a f x H Y) (c : Partial row vec a f x i m) :
    Partial row vec a f x i (m.update ctl 1) := by
  have fr := SameOutside.update_singleton m ctl 1
  exact ⟨c.toCursor.transfer b, (fr 21 (by decide)).trans c.den, (fr 20 (by decide)).trans c.acc⟩

theorem reset_run (b : Bounds W row vec a f x H Y) (c : Cursor row vec a f x 0 m)
    (d : m 21 = (dotDen a f : ℤ)) :
    Runs W (block resetOps) m 2 scanWrites (Partial row vec a f x n) := by
  have wr : writesIn scanWrites resetOps m := by
    simp [resetOps, writesIn, writeAddress, Named.Op.lower, mem_scan]
  refine Runs.block resetOps ?_ wr ⟨⟨c.data.scan b (evalBlock_frame wr), ?_, ?_⟩, ?_, ?_⟩
  · have room := b.room
    have cnt := addrWord b.len
    simp [resetOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, c.data.count]
    omega
  all_goals simp [resetOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    c.data.count, c.one, d, sum_start]

theorem clear_eq_mul (D : ℕ) (q : ℚ) :
    q.num * ((D : ℤ) / (q.den : ℤ)) = clear D q := rfl

theorem clear_run (b : Bounds W row vec a f x H Y) (j : Fin n)
    (c : Partial row vec a f x (j.val+1) m) (ptr : m 24 = ((slot row j.val+1 : ℕ) : ℤ)) :
    Runs W (block clearOps) m 5 scanWrites (fun u =>
      Partial row vec a f x (j.val+1) u ∧ u 26 = clear (dotDen a f) (f j)) := by
  have high : 256 < slot row j.val := by have := b.high; unfold slot; omega
  have sep : ∀ {l : ℕ}, l ≤ 40 → slot row j.val ≠ l := by intro l hl; omega
  have wr : writesIn scanWrites clearOps m := by
    simp [clearOps, writesIn, writeAddress, Named.Op.lower, mem_scan]
  refine Runs.block clearOps ?_ wr
    ⟨⟨⟨c.data.scan b (evalBlock_frame wr), ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · have room := b.room
    have lim := b.addr j
    have hp := address_word lim.le
    have hp' := addrWord (W := W) (show slot row j.val ≤ W.hi by omega)
    have one : 1 ≤ (W.env 0).width := b.one
    have den : addressBits (f j).den ≤ (W.env 0).width := (b.fields j).size.2.trans b.fieldWord
    have num : bits (f j).num ≤ (W.env 0).width := (b.fields j).size.1.trans b.fieldWord
    have acc : addressBits (dotDen a f) ≤ (W.env 0).width := b.denWord
    have div := b.divWord (f j)
    simp at hp
    simp (disch := decide) [sep, clearOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, ptr, c.data.dens, c.data.nums, c.den, c.one]
    omega
  all_goals simp (disch := decide) [sep, clearOps, evalBlock, Named.Op.lower, eval,
    Finsupp.update_apply, ptr, c.data.dens, c.data.nums, c.den, c.one, c.counter, c.acc, clear_eq_mul]

theorem term_run (b : Bounds W row vec a f x H Y) (j : Fin n)
    (c : Partial row vec a f x (j.val+1) m) (coef : m 26 = clear (dotDen a f) (f j)) :
    Runs W (block termOps) m 5 scanWrites (Partial row vec a f x j.val) := by
  obtain ⟨high, lim⟩ := b.vector (Nat.zero_lt_of_lt j.isLt)
  have sep : ∀ {l : ℕ}, l ≤ 40 → vec + j.val ≠ l := by intro l hl; omega
  have addr : ((vec : ℤ) + (j.val : ℤ)).toNat = vec + j.val := by omega
  have wr : writesIn scanWrites termOps m := by
    simp [termOps, writesIn, writeAddress, Named.Op.lower, mem_scan]
  refine Runs.block termOps ?_ wr ⟨⟨c.data.scan b (evalBlock_frame wr), ?_, ?_⟩, ?_, ?_⟩
  · have room := b.room
    have hp := address_word (w := W) (show vec+j.val ≤ W.hi by omega)
    have base := addrWord (W := W) (show vec ≤ W.hi by omega)
    have rem := address_word (w := W) (show j.val+1 ≤ W.hi from j.isLt.trans_le b.len)
    have new := addrWord (W := W) (j.isLt.trans_le b.len).le
    have one : 1 ≤ (W.env 0).width := b.one
    have acc := b.sumWord (j.val+1)
    have hw := b.clearWord (b.fields j)
    have ix := b.intWord j
    have ht := b.termWord j
    simp at hp rem
    simp (disch := decide) [sep, termOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, c.data.coords, c.data.entry, addr,
      c.one, c.counter, c.acc, coef]
    omega
  all_goals simp (disch := decide) [sep, termOps, evalBlock, Named.Op.lower, eval,
    Finsupp.update_apply, c.data.coords, c.data.entry, addr, c.den, c.one, c.counter,
    c.acc, coef, sum_step j]

theorem num_round (b : Bounds W row vec a f x H Y) (j : Fin n)
    (c : Partial row vec a f x (j.val+1) m) :
    Runs W numBody m 13 scanWrites (Partial row vec a f x j.val) := by
  apply (index_run b j c.toCursor).seq_same (j := 5+5)
  rintro u _ ⟨cursor, ptr, acc, den⟩
  exact (clear_run b j ⟨cursor, den.trans c.den, acc.trans c.acc⟩ ptr).seq_same fun _ _ r =>
    term_run b j r.1 r.2

theorem num_run (b : Bounds W row vec a f x H Y) (c : Cursor row vec a f x 0 m)
    (d : m 21 = (dotDen a f : ℤ)) :
    Runs W (.seq (block resetOps) numLoop) m (2 + (n*(13+3)+3)) scanWrites
      (Partial row vec a f x 0) := by
  apply (reset_run b c d).seq_same
  intro u _ init
  exact Runs.countdown (r := r[22]) (body := numBody) (ticks := 13)
    (I := Partial row vec a f x) b.room scan_control b.len init
    (fun _ _ r => r.counter) (fun _ _ r => r.transfer b)
    (fun j _ hj r => num_round b ⟨j, hj⟩ r)

#print axioms num_run

end CVPRelease.CenterRAM

