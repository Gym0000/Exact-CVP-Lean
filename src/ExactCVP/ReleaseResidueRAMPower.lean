import ExactCVP.ReleaseResidueRAMText

/-! Multiplication by the resident modulus exactly once per coordinate. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.ResidueRAM
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {n p H src dst i j : ℕ} {w : Window} {m u : LinftySVP.Algorithm.Memory}
    {x : Tape n H}

theorem Bounds.power (b : Bounds w n H src dst) (hp : 0 < p)
    (small : p < 2 ^ (H+17)) (hi : i ≤ n) : (p ^ i).size ≤ w.width :=
  (pow_size hp small hi).trans (by have := b.wide; omega)

theorem Bounds.base (b : Bounds w n H src dst) (small : p < 2 ^ (H+17)) :
    p.size ≤ w.width := (Nat.size_le.mpr small).trans (by have := b.wide; omega)

theorem Bounds.count (b : Bounds w n H src dst) (hj : j ≤ n) :
    LinftySVP.Algorithm.addressBits j ≤ (w.env 0).width := address_word (by have := b.outEnd; omega)

theorem Bounds.one (b : Bounds w n H src dst) : LinftySVP.Algorithm.bits (1 : ℤ) ≤ (w.env 0).width :=
  address_word (by have := b.room; omega : 1 ≤ w.hi)

/-- After i multiplications there are j left to do. -/
structure Product (m : LinftySVP.Algorithm.Memory) (p i j : ℕ) : Prop where
  modulus : m 221 = (p : ℤ)
  value : m 202 = ((p ^ i : ℕ) : ℤ)
  left : m 22 = (j : ℤ)
  one : m 23 = 1

theorem Product.back (h : Product m p i j) : Product (m.update ctl 1) p i j := by
  constructor <;> simp [Finsupp.update_apply, show ctl = 256 from rfl,
    h.modulus, h.value, h.left, h.one]

private theorem init_path (b : Bounds w n H src dst) (e : Entry m p src dst x) :
    ∃ v, Ticket.Path w scratch (block powerInit) m v 4 [] ∧ Product v p 0 n := by
  have room := b.room
  have wn := b.count le_rfl
  have safe : safeBlock w powerInit m := by
    simp [powerInit, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, e.count, b.one,
      show LinftySVP.Algorithm.bits (0 : ℤ) = 0 from rfl]
    omega
  have wr : writesIn scratch powerInit m := by
    simp [powerInit, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, Ticket.Path.block powerInit safe wr, ?_⟩
  constructor <;> simp [powerInit, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    e.count, e.modulus]

private theorem multiply_path (hp : 0 < p) (small : p < 2 ^ (H+17))
    (b : Bounds w n H src dst) (len : i + (j+1) = n) (h : Product m p i (j+1)) :
    ∃ v, Ticket.Path w scratch (block multiply) m v 2 [] ∧ Product v p (i+1) j := by
  have room := b.room
  have wp : LinftySVP.Algorithm.addressBits p ≤ (w.env 0).width := PickTicket.data_nat (b.base small)
  have wt : LinftySVP.Algorithm.bits ((p : ℤ)^i) ≤ (w.env 0).width := by
    simpa only [Nat.cast_pow] using (show LinftySVP.Algorithm.bits ((p^i : ℕ) : ℤ) ≤ (w.env 0).width from
      PickTicket.data_nat (b.power hp small (by omega : i ≤ n)))
  have wj : LinftySVP.Algorithm.bits ((j : ℤ)+1) ≤ (w.env 0).width := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (show LinftySVP.Algorithm.bits ((j+1 : ℕ) : ℤ) ≤ (w.env 0).width from b.count (by omega))
  have safe : safeBlock w multiply m := by
    simp [multiply, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, h.modulus, h.value, h.left, h.one,
      wt, wj, b.one]
    omega
  have wr : writesIn scratch multiply m := by
    simp [multiply, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, Ticket.Path.block multiply safe wr, ?_⟩
  constructor <;> simp [multiply, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    h.modulus, h.value, h.left, h.one, pow_succ]

theorem power_loop_path (hp : 0 < p) (small : p < 2 ^ (H+17))
    (b : Bounds w n H src dst) (len : i+j = n) (h : Product m p i j) :
    ∃ u, Ticket.Path w scratch powerLoop m u (5*j+3) [] ∧ Product u p n 0 := by
  have paid : LinftySVP.Algorithm.bits (m 22) ≤ (w.env 0).width := by rw [h.left]; exact b.count (by omega : j ≤ n)
  induction j generalizing i m with
  | zero =>
    have off : ¬0 < m 22 := by simp [h.left]
    rw [Nat.add_zero] at len
    exact ⟨_, Ticket.Path.finish (r := r[22]) off b.room ctrl_mem paid, len ▸ h.back⟩
  | succ j ih =>
    have on : 0 < m 22 := by rw [h.left]; omega
    obtain ⟨v, f, hv⟩ := multiply_path hp small b len h
    have next := hv.back
    obtain ⟨u, g, out⟩ := ih (i := i+1) (by omega) next
      (by rw [next.left]; exact b.count (by omega : j ≤ n))
    rw [show 5*(j+1)+3 = 1+2+2+(5*j+3) by omega]
    exact ⟨u, Ticket.Path.more (r := r[22]) on b.room ctrl_mem paid f g, out⟩

/-- The product costs five ticks per coordinate, including the loop transfers. -/
theorem power_path (hp : 0 < p) (small : p < 2 ^ (H+17))
    (b : Bounds w n H src dst) (e : Entry m p src dst x) :
    ∃ u, Ticket.Path w scratch powerText m u (5*n+7) [] ∧ Product u p n 0 := by
  obtain ⟨v, f, h⟩ := init_path b e
  obtain ⟨u, g, out⟩ := power_loop_path hp small b (Nat.zero_add n) h
  rw [show 5*n+7 = 4+(5*n+3) by omega]
  exact ⟨u, f.seq g, out⟩

#print axioms power_path

end CVPRelease.ResidueRAM
