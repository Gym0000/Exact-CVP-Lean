import ExactCVP.ReleaseNetFrontPower

/-! # Derive the bin width and read the two consecutive words -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits
open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstr,
  writeAddress → opWrite
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.NetFront
open NetTape (Bits Tape binBits unpack)

variable {w : Window} {m z : LinftySVP.Algorithm.Memory} {p n H k l : ℕ} {x : Tape n H}

private theorem seed_path (b : Bounds w p n H) (e : Entry m p x) :
    ∃ z, Ticket.Path w writes (block seed) m z 2 [] ∧ z 20 = (H : ℤ) := by
  have room := b.room
  have wh : addrBits H ≤ (w.env 0).width :=
    address_word (by have := b.height_le; omega : H ≤ w.hi)
  have safe : safeBlock w seed m := by
    simp [seed, safeBlock, safeOp, Named.Op.lower, opInstr, opEval,
      operands, memoryAddresses, Finsupp.update_apply, e.height, show ramBits (0 : ℤ) = 0 from rfl]
    omega
  have wr : writesIn writes seed m := by simp [seed, writesIn, Named.Op.lower, opWrite]
  refine ⟨_, Ticket.Path.block seed safe wr, ?_⟩
  simp [seed, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, e.height]

structure Started (p H : ℕ) (m : LinftySVP.Algorithm.Memory) : Prop where
  base : m 200 = (p : ℤ)
  len : m 201 = (binBits H : ℤ)
  saved : m 213 = (binBits H : ℤ)

private theorem start_path (b : Bounds w p n H) (base : m 212 = (p : ℤ))
    (size : m 21 = (binBits H : ℤ)) :
    ∃ z, Ticket.Path w writes (block start) m z 4 [] ∧ Started p H z := by
  have room := b.room
  have wp : addrBits p ≤ (w.env 0).width :=
    address_word (by have := b.fit; omega : p ≤ w.hi)
  have wk : addrBits (binBits H) ≤ (w.env 0).width :=
    (Setup.size_self _).trans ((bin_le H).trans (by have := b.roomBits; omega))
  have safe : safeBlock w start m := by
    simp [start, safeBlock, safeOp, Named.Op.lower, opInstr, opEval, operands, memoryAddresses,
      Finsupp.update_apply, base, size, show ramBits (0 : ℤ) = 0 from rfl]
    omega
  have wr : writesIn writes start m := by simp [start, writesIn, Named.Op.lower, opWrite]
  refine ⟨_, Ticket.Path.block start safe wr, ?_⟩
  constructor <;> simp [start, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, base, size]

theorem count_path (b : Bounds w p n H) (e : Entry m p x) :
    ∃ z, Ticket.Path w writes countText m z (7 * binBits H + 10) [] ∧ Started p H z := by
  obtain ⟨y, f, init⟩ := seed_path b e
  have wide : H.size ≤ (w.env 0).width := (Setup.size_self H).trans (by have := b.roomBits; omega)
  obtain ⟨s, g, len⟩ := PickTicket.size_path b.room wide init
  rw [size_eq] at g len
  have gg := Lookup.widenPath g (counter_sub.trans (candidate_sub.trans active_sub))
  obtain ⟨z, h, out⟩ := start_path b (e.frame b (f.frame.trans gg.frame)).base len
  rw [show 7 * binBits H + 10 = 2+(1+(7*binBits H+3)+4) by omega]
  exact ⟨z, f.seq (gg.seq h), out⟩

private theorem next_path (b : Bounds w p n H) (saved : m 213 = (binBits H : ℤ))
    (len : m 201 = (binBits H : ℤ)) (val : m 20 = (u x : ℤ))
    (ptr : m 21 = ((p+binBits H : ℕ) : ℤ)) (zero : m 22 = 0) :
    ∃ z, Ticket.Path w writes (block nextBin) m z 2 [] ∧
      Started (p+binBits H) H z ∧ z 214 = (u x : ℤ) := by
  have room := b.room
  have fit := b.fit
  unfold NetTape.length at fit
  have wp := address_word (w := w) (i := p+binBits H) (by omega)
  rw [Nat.cast_add] at wp
  have wu : addrBits (u x) ≤ (w.env 0).width := (word_width (firstBits x)).trans
    ((bin_le H).trans (by have := b.roomBits; omega))
  have safe : safeBlock w nextBin m := by
    simp [nextBin, safeBlock, safeOp, Named.Op.lower, opInstr, opEval,
      operands, memoryAddresses, Finsupp.update_apply, val, ptr, zero, wp,
      show ramBits (0 : ℤ) = 0 from rfl]
    omega
  have wr : writesIn writes nextBin m := by simp [nextBin, writesIn, Named.Op.lower, opWrite]
  refine ⟨_, Ticket.Path.block nextBin safe wr, ⟨?_, ?_, ?_⟩, ?_⟩
  all_goals simp [nextBin, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
    val, ptr, zero, saved, len]

def binReads (p : ℕ) (x : Tape n H) : Ticket.Reads :=
  PickTicket.tagReads p (List.ofFn (firstBits x)) ++
    PickTicket.tagReads (p+binBits H) (List.ofFn (secondBits x))

structure Packed (p : ℕ) (x : Tape n H) (m : LinftySVP.Algorithm.Memory) : Prop where
  size : m 213 = (binBits H : ℤ)
  left : m 214 = (u x : ℤ)
  right : m 20 = (v x : ℤ)
  cursor : m 21 = (modPtr p H : ℤ)
  zero : m 22 = 0
  one : m 23 = 1

/-- This stage runs before either padding test, including when the first bin is bad. -/
theorem bins_path (b : Bounds w p n H) (e : Entry m p x) (a : Started p H m) :
    ∃ z, Ticket.Path w writes binsText m z (18 * binBits H + 16) (binReads p x) ∧
      Packed p x z := by
  have wide := (bin_le H).trans (show H ≤ w.width by have := b.wide; omega)
  obtain ⟨s, f, left, ptr, zero, _⟩ := pack_path b.room (e.regions b).first wide a.base a.len
  obtain ⟨y, g, next, saved⟩ := next_path (x := x) b ((f.frame 213 (by decide)).trans a.saved)
    ((f.frame 201 (by decide)).trans a.len) left ptr zero
  have fs := Lookup.widenPath f draw_writes
  have ey := e.frame b (fs.frame.trans g.frame)
  obtain ⟨z, h, right, tail, hz, ho⟩ := pack_path b.room (ey.regions b).second wide next.base next.len
  rw [show 18 * binBits H + 16 = Draw.ticks (binBits H) + (2 + Draw.ticks (binBits H))
    by unfold Draw.ticks; omega]
  exact ⟨z, fs.seq (g.seq (Lookup.widenPath h draw_writes)),
    (h.frame 213 (by decide)).trans next.saved, (h.frame 214 (by decide)).trans saved,
    right, tail, hz, ho⟩

theorem packed_path (b : Bounds w p n H) (e : Entry m p x) :
    ∃ z, Ticket.Path w writes (.seq countText binsText) m z
      (25 * binBits H + 26) (binReads p x) ∧ Packed p x z := by
  obtain ⟨y, f, a⟩ := count_path b e
  obtain ⟨z, g, out⟩ := bins_path b (e.frame b f.frame) a
  rw [show 25 * binBits H + 26 = 7 * binBits H + 10 + (18 * binBits H + 16) by omega]
  exact ⟨z, f.seq g, out⟩

#print axioms count_path
#print axioms packed_path
end CVPRelease.NetFront
