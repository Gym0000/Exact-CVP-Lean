import ExactCVP.ReleaseResidueRAMAttempt

/-! One output round. The store overwrites the cell without reading its old value. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.ResidueRAM

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {n p H src dst i j : ℕ} {w : Window} {m u : LinftySVP.Algorithm.Memory}
    {x : Tape n H}

variable {q ptr : ℕ}

structure Cursor (m : LinftySVP.Algorithm.Memory) (p ptr j q : ℕ) : Prop where
  modulus : m 221 = (p : ℤ)
  value : m 20 = (q : ℤ)
  next : m 21 = (ptr : ℤ)
  left : m 22 = (j : ℤ)
  one : m 23 = 1

theorem Cursor.back (c : Cursor m p ptr j q) : Cursor (m.update ctl 1) p ptr j q := by
  constructor <;> simp [show ctl = 256 from rfl, Finsupp.update_apply, c.modulus,
    c.value, c.next, c.left, c.one]

theorem digit_init_path (b : Bounds w n H src dst) (e : Entry m p src dst x)
    (s : Selected m p src x) (fit : (accepted p x).size ≤ w.width) :
    ∃ u, Ticket.Path w Draw.writes (block digitInit) m u 3 [] ∧
      Cursor u p dst n (accepted p x) := by
  have room := b.room
  have endOK := b.outEnd
  have wn := b.count le_rfl
  have wd : LinftySVP.Algorithm.addressBits dst ≤ (w.env 0).width := address_word (by omega)
  have wv : LinftySVP.Algorithm.addressBits (accepted p x) ≤ (w.env 0).width :=
    PickTicket.data_nat fit
  have safe : safeBlock w digitInit m := by
    simp [digitInit, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, s.zero, s.chosen, e.count, e.target,
      show LinftySVP.Algorithm.bits (0 : ℤ) = 0 from rfl]
    omega
  have wr : writesIn Draw.writes digitInit m := by
    simp [digitInit, writesIn, Named.Op.lower, writeAddress, Draw.writes]
  refine ⟨_, Ticket.Path.block digitInit safe wr, ?_⟩
  constructor <;> simp [digitInit, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    s.chosen, s.zero, s.one, e.count, e.target, e.modulus]

/-- The round reads the quotient, pointer, countdown, one and modulus.
The address may be below the register bank if the layout permits it. -/
theorem put_path (hp : 0 < p) (small : p < 2 ^ (H+17)) (b : Bounds w n H src dst)
    (start : dst ≤ ptr) (endOK : ptr+(j+1) ≤ dst+n) (fit : q.size ≤ w.width)
    (c : Cursor m p ptr (j+1) q) :
    ∃ u, Ticket.Path w (digitWrites ptr 1) (block putDigit) m u 5 [] ∧
      u ptr = ((q % p : ℕ) : ℤ) ∧ Cursor u p (ptr+1) j (q/p) := by
  have room := b.room
  have endFit := b.outEnd
  obtain ⟨free, abi⟩ := b.free ptr start (by omega)
  rw [mem_scratch] at free
  have ne20 : 20 ≠ ptr := by omega
  have ne21 : 21 ≠ ptr := by omega
  have ne22 : 22 ≠ ptr := by omega
  have ne23 : 23 ≠ ptr := by omega
  have ne221 : 221 ≠ ptr := by omega
  have wp : LinftySVP.Algorithm.addressBits p ≤ (w.env 0).width := PickTicket.data_nat (b.base small)
  have wq : LinftySVP.Algorithm.addressBits q ≤ (w.env 0).width := PickTicket.data_nat fit
  have loc : LinftySVP.Algorithm.addressBits ptr ≤ (w.env 0).width := address_word (by omega)
  have wj : LinftySVP.Algorithm.bits ((j : ℤ)+1) ≤ (w.env 0).width := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (show LinftySVP.Algorithm.bits ((j+1 : ℕ) : ℤ) ≤ (w.env 0).width from b.count (by omega))
  have wrd : LinftySVP.Algorithm.bits ((q : ℤ) % (p : ℤ)) ≤ (w.env 0).width := by
    rw [← Int.natCast_emod, Setup.bits_nat]
    exact (Nat.size_le_size (Nat.mod_lt q hp).le).trans wp
  have safe : safeBlock w putDigit m := by
    simp [putDigit, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, c.modulus, c.value, c.left, c.next, c.one, ne20,
      ne21, ne22, ne23, ne221, wrd, wj, b.one]
    omega
  have wr : writesIn (digitWrites ptr 1) putDigit m := by
    simp [putDigit, writesIn, Named.Op.lower, writeAddress, eval, Finsupp.update_apply, c.next]
  refine ⟨_, Ticket.Path.block putDigit safe wr, ?_, ?_⟩
  · simp [putDigit, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, c.modulus,
      c.value, c.next, Ne.symm ne20, Ne.symm ne21, Ne.symm ne22]
  · constructor <;> simp [putDigit, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      c.modulus, c.value, c.next, c.left, c.one, ne20, ne21, ne22, ne23, ne221]

#print axioms put_path

end CVPRelease.ResidueRAM
