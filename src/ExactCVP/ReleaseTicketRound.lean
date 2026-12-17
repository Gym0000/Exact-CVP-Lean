import ExactCVP.ReleaseTicketProgram

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Ticket

variable {N base t lo hi : ℕ} {w : Window} {m : Memory} {p : Fin N → ℕ} {i : Fin N}

/-- The positive loop test makes this the index of a real record. -/
def mid (lo hi : ℕ) := lo + (hi - lo) / 2

theorem mid_bounds (h : lo < hi) : lo ≤ mid lo hi ∧ mid lo hi < hi := by
  unfold mid
  omega

structure Probed (m : Memory) (lo hi : ℕ) (i : Fin N) (p : Fin N → ℕ) (t : ℕ)
    : Prop extends Cursor m lo hi where
  half : m 25 = (((hi-lo)/2 : ℕ) : ℤ)
  middle : m 26 = (i.val : ℤ)
  diff : m 27 = (p i : ℤ) - (t : ℤ)

theorem Bounds.cell_out (b : Bounds w base p t) (i : Fin N) : base+i.val ∉ writes :=
  fun h => Finset.disjoint_left.mp b.away h (mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩)

/-- The physical load reads the old resident word, even in arbitrary scratch memory. -/
theorem probe_path (b : Bounds w base p t) (e : Entry m base p t) (c : Cursor m lo hi)
    (active : lo < hi) (endOK : hi ≤ N) (hm : mid lo hi = i.val) :
    ∃ u, Path w writes (block probe) m u 5 [(base+i.val, (p i : ℤ))] ∧
      Probed u lo hi i p t := by
  have room := b.room
  have fits := b.fits
  have away := b.cell_out i
  rw [mem_writes] at away
  have n25 : base+i.val ≠ 25 := by omega
  have n26 : base+i.val ≠ 26 := by omega
  have n27 : base+i.val ≠ 27 := by omega
  have gap : addressBits (hi-lo) ≤ (w.env 0).width := address_word (i := hi-lo) (by omega)
  have two : bits (2 : ℤ) ≤ (w.env 0).width := address_word (i := 2) (by omega)
  have low : addressBits lo ≤ (w.env 0).width := address_word (i := lo) (by omega)
  have div := address_word (w := w) (i := (hi-lo)/2) (by omega)
  have middle : addressBits i.val ≤ (w.env 0).width := address_word (i := i.val) (by omega)
  have ptr : addressBits base ≤ (w.env 0).width := address_word (i := base) (by omega)
  have addr := address_word (w := w) (i := base+i.val) (by omega)
  have wt : addressBits t ≤ (w.env 0).width := data_word b.ticket
  have wp : addressBits (p i) ≤ (w.env 0).width := data_word (b.cells i)
  have half : ((hi-lo : ℕ) : ℤ) / 2 = (((hi-lo)/2 : ℕ) : ℤ) :=
    (Int.natCast_ediv _ 2).symm
  have center : (lo : ℤ) + (((hi-lo)/2 : ℕ) : ℤ) = (i.val : ℤ) := by
    unfold mid at hm
    omega
  rw [← half] at center
  rw [← half] at div
  rw [Nat.cast_add] at addr
  have address : ((base : ℤ) + (i.val : ℤ)).toNat = base+i.val := by omega
  have read : m (base+i.val) = (p i : ℤ) := e.cells i
  have safe : safeBlock w probe m := by
    simp [probe, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, c.lower, c.gap, c.two, e.ptr, e.ticket,
      center, address, n25, n26, n27, read, div, addr]
    omega
  have written : writesIn writes probe m := by
    simp [probe, writesIn, Named.Op.lower, Op.writeAddress]
  have log : Path.observations probe m = [(base+i.val, (p i : ℤ))] := by
    simp [probe, Path.observations, observe, Named.Op.lower, Op.instruction, Op.eval,
      Finsupp.update_apply, c.lower, c.gap, c.two, e.ptr, center, address,
      n25, n26, n27, read]
  have path := Path.block probe safe written
  rw [log] at path
  refine ⟨_, path, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor <;> simp [probe, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      c.lower, c.upper, c.gap, c.two, c.one]
  all_goals
    simp [probe, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, c.lower, c.gap,
      c.two, e.ptr, e.ticket, center, address, n25, n26, n27, read]

end CVPRelease.Ticket
