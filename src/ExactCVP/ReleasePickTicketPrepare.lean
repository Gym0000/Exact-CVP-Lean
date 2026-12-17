import ExactCVP.ReleasePickTicketSize
import ExactCVP.ReleasePickTicketPack

/-! # Read the total once and enter the attempt loop -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.PickTicket

variable {n base src r T t : ℕ} {w : Window} {m u : Memory}
  {A : Fin n → ℕ} {i₀ : Fin n}
  {x : Weights.FlatTape (Weights.Pure.total A) r}

/-- The registers that persist through the reader and the strict guard. -/
structure Cursor (m : Memory) (src r T : ℕ) (i₀ : Fin n) : Prop where
  start : m 200 = (src : ℤ)
  width : m 201 = (Nat.clog 2 T : ℤ)
  count : m 203 = (r : ℤ)
  total : m 204 = (T : ℤ)
  row : m 215 = (i₀.val : ℤ)
  flag : m 216 = 1

/-- Only the remaining tape and the original resident array are needed. -/
structure Ready (m : Memory) (base src : ℕ) (A : Fin n → ℕ) (i₀ : Fin n)
    (y : Weights.Tape (Weights.Pure.total A) r) : Prop
    extends Table m base A, Cursor m src r (Weights.Pure.total A) i₀ where
  tape : TapeAt m src y

theorem data_nat (h : t.size ≤ w.width) : t.size ≤ (w.env 0).width :=
  h.trans (by simp only [Window.env]; omega)

theorem fetch_path (hn : 0 < n) (pos : 0 < Weights.Pure.total A)
    (b : Bounds w base n src r (Weights.Pure.total A)) (e : Table m base A) :
    ∃ u, Ticket.Path w writes (block fetchTotal) m u 5
        [(base + (n-1), (Weights.Pure.total A : ℤ))] ∧
      u 204 = (Weights.Pure.total A : ℤ) ∧ u 20 = ((Weights.Pure.total A - 1 : ℕ) : ℤ) := by
  have room := b.room
  have fit := b.arrayEnd
  have away := b.arrayAway (n-1) (by omega)
  rw [mem_writes] at away
  have ne20 : base+(n-1) ≠ 20 := by omega
  have ne21 : base+(n-1) ≠ 21 := by omega
  have eq : (base : ℤ) + ((n : ℤ)-1) = ((base+(n-1) : ℕ) : ℤ) := by omega
  have addr : ((base : ℤ) + ((n : ℤ)-1)).toNat = base+(n-1) := by omega
  have ptr : addressBits base ≤ (w.env 0).width := address_word (by omega)
  have len : addressBits n ≤ (w.env 0).width := address_word (by omega)
  have last : bits ((n : ℤ)-1) ≤ (w.env 0).width := by
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub hn]
    exact address_word (by omega)
  have loc : bits ((base : ℤ) + ((n : ℤ)-1)) ≤ (w.env 0).width := by
    rw [eq]
    exact address_word (by omega)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have data : addressBits (Weights.Pure.total A) ≤ (w.env 0).width := data_nat b.totalBits
  have safe : safeBlock w fetchTotal m := by
    simp [fetchTotal, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, e.len, e.ptr, addr, ne20, ne21,
      e.last hn, last, loc, one]
    omega
  have wr : writesIn writes fetchTotal m := by
    simp [fetchTotal, writesIn, Named.Op.lower, Op.writeAddress]
  have obs : Ticket.Path.observations fetchTotal m =
      [(base+(n-1), (Weights.Pure.total A : ℤ))] := by
    simp [fetchTotal, Ticket.Path.observations, Ticket.observe, Named.Op.lower,
      Op.instruction, Op.eval, Finsupp.update_apply, e.len, e.ptr, addr, ne20, ne21, e.last hn]
  have path := Ticket.Path.block fetchTotal safe wr
  rw [obs] at path
  refine ⟨_, path, ?_⟩
  simp [fetchTotal, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, e.len, e.ptr,
    addr, ne20, ne21, e.last hn, Nat.cast_sub pos]

private theorem start_path (b : Bounds w base n src r (Weights.Pure.total A))
    (e : Entry m base src A i₀ x) (pos : 0 < Weights.Pure.total A)
    (width : m 21 = (Nat.clog 2 (Weights.Pure.total A) : ℤ))
    (total : m 204 = (Weights.Pure.total A : ℤ)) :
    ∃ u, Ticket.Path w writes (block startTape) m u 6 [] ∧
      Cursor u src r (Weights.Pure.total A) i₀ := by
  have room := b.room
  have fit := b.arrayEnd
  have endOK := b.tapeEnd
  have count : addressBits r ≤ (w.env 0).width := data_nat b.countBits
  have beginOK : addressBits src ≤ (w.env 0).width := address_word (by omega)
  have wid : addressBits (Nat.clog 2 (Weights.Pure.total A)) ≤ (w.env 0).width :=
    data_nat ((Setup.size_self _).trans ((clog_le_size pos).trans b.totalBits))
  have fb : addressBits i₀.val ≤ (w.env 0).width := address_word (by omega)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have safe : safeBlock w startTape m := by
    simp [startTape, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, e.start, e.count, e.fallback,
      width, one, show bits (0 : ℤ) = 0 from rfl]
    omega
  have wr : writesIn writes startTape m := by
    simp [startTape, writesIn, Named.Op.lower, Op.writeAddress]
  refine ⟨_, Ticket.Path.block startTape safe wr, ?_⟩
  constructor <;> simp [startTape, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    e.start, e.count, e.fallback, width, total]

/-- The single indirect load before the first test is the last inclusive sum. -/
theorem prepare_path (pos : 0 < Weights.Pure.total A)
    (b : Bounds w base n src r (Weights.Pure.total A)) (e : Entry m base src A i₀ x) :
    ∃ u, Ticket.Path w writes prepare m u (15 + 7 * Nat.clog 2 (Weights.Pure.total A))
        [(base + (n-1), (Weights.Pure.total A : ℤ))] ∧
      Ready u base src A i₀ (Weights.blocks x) := by
  obtain ⟨v, f, total, pred⟩ := fetch_path (Nat.zero_le i₀.val |>.trans_lt i₀.isLt) pos b e.toTable
  have wide : (Weights.Pure.total A - 1).size ≤ (w.env 0).width :=
    data_nat ((Nat.size_le_size (Nat.sub_le ..)).trans b.totalBits)
  obtain ⟨y, g, width⟩ := size_path b.room wide pred
  rw [size_pred pos] at g width
  have ey := (e.frame b f.frame).frame b (g.frame.mono size_sub)
  obtain ⟨u, h, cur⟩ := start_path b ey pos width ((g.frame 204 (by decide)).trans total)
  have eu := ey.frame b h.frame
  rw [show 15 + 7 * Nat.clog 2 (Weights.Pure.total A) =
    5 + (1 + (7 * Nat.clog 2 (Weights.Pure.total A) + 3) + 6) by omega]
  exact ⟨u, f.seq ((Lookup.widenPath g size_sub).seq h), eu.toTable, cur, tapeAt_flat eu.tape⟩

#print axioms prepare_path

end CVPRelease.PickTicket
