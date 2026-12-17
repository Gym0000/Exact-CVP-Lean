import ExactCVP.ReleaseNetFrontBins

/-! # Paid comparisons, descriptor arithmetic and exact padding defaults -/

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

/-- The three neutral results remain zero on a padding return. -/
structure Tested (x : Tape n H) (m : LinftySVP.Algorithm.Memory) : Prop where
  size : m 213 = (binBits H : ℤ)
  left : m 214 = (u x : ℤ)
  right : m 215 = (v x : ℤ)
  testU : m 202 = (H : ℤ) + 1 - u x
  testV : m 203 = (H : ℤ) + 1 - v x
  flag : m 220 = 0
  modZero : m 221 = 0
  mulZero : m 222 = 0

structure Compared (p : ℕ) (x : Tape n H) (m : LinftySVP.Algorithm.Memory) : Prop
    extends Tested x m where
  cursor : m 21 = (modPtr p H : ℤ)
  zero : m 22 = 0
  one : m 23 = 1

structure Decoded (p : ℕ) (x : Tape n H) (m : LinftySVP.Algorithm.Memory) : Prop
    extends Tested x m where
  ptr : m 200 = (modPtr p H : ℤ)
  exp : m 201 = ((u x + 16 : ℕ) : ℤ)
  residue : m 223 = (resPtr p H : ℤ)
  reserved : m 224 = (Residue.budget n H 1 : ℤ)

theorem compare_path (b : Bounds w p n H) (e : Entry m p x) (a : Packed p x m) :
    ∃ z, Ticket.Path w writes (block compareBins) m z 7 [] ∧ Compared p x z := by
  have room := b.room
  have fit := b.height_le
  have wh : addrBits H ≤ (w.env 0).width := address_word (by omega)
  have limit : ramBits ((H : ℤ)+1) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := H+1) (by omega)
  have wb := (bin_le H).trans (show H ≤ (w.env 0).width by have := b.roomBits; omega)
  have wu : addrBits (u x) ≤ (w.env 0).width := (word_width (firstBits x)).trans wb
  have wv : addrBits (v x) ≤ (w.env 0).width := (word_width (secondBits x)).trans wb
  have wo : ramBits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have safe : safeBlock w compareBins m := by
    simp [compareBins, safeBlock, safeOp, Named.Op.lower, opInstr, opEval,
      operands, memoryAddresses, Finsupp.update_apply, e.height, a.left, a.right, a.zero, a.one,
      limit, wo, show ramBits (0 : ℤ) = 0 from rfl]
    omega
  have wr : writesIn writes compareBins m := by
    simp [compareBins, writesIn, Named.Op.lower, opWrite]
  refine ⟨_, Ticket.Path.block compareBins safe wr, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  all_goals simp [compareBins, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
    e.height, a.size, a.left, a.right, a.cursor, a.zero, a.one]

theorem layout_path (b : Bounds w p n H) (e : Entry m p x) (a : Compared p x m) :
    ∃ z, Ticket.Path w writes (block layout) m z 7 [] ∧ Decoded p x z := by
  have room := b.room
  have fit := b.height_le
  have wh : addrBits H ≤ (w.env 0).width := address_word (by omega)
  have wn : addrBits n ≤ (w.env 0).width := address_word b.rank_le
  have wp : addrBits (modPtr p H) ≤ (w.env 0).width :=
    address_word (i := modPtr p H) (by have := (e.regions b).offset.fit; omega)
  have wu : addrBits (u x) ≤ (w.env 0).width := (word_width (firstBits x)).trans
    ((bin_le H).trans (by have := b.roomBits; omega))
  have wo : ramBits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have c : ramBits (16 : ℤ) ≤ (w.env 0).width := address_word (by omega : 16 ≤ w.hi)
  have off : ramBits ((H : ℤ)+16) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := H+16) (by omega)
  have stride : ramBits ((H : ℤ)+16+1) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := H+16+1) (by omega)
  have safe : safeBlock w layout m := by
    simp [layout, safeBlock, safeOp, Named.Op.lower, opInstr, opEval,
      operands, memoryAddresses, Finsupp.update_apply, e.rank, e.height, a.cursor, a.left,
      a.zero, a.one, wo, c, off, stride, show ramBits (0 : ℤ) = 0 from rfl]
    omega
  have wr : writesIn writes layout m := by simp [layout, writesIn, Named.Op.lower, opWrite]
  refine ⟨_, Ticket.Path.block layout safe wr, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  all_goals simp [layout, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
    e.rank, e.height, a.size, a.left, a.right, a.cursor, a.zero, a.one, a.testU, a.testV,
    a.flag, a.modZero, a.mulZero, resPtr, Residue.budget, add_assoc]

/-- The comparison word is paid even for a bin that exceeds the height. -/
theorem test_width (b : Bounds w p n H) {d : ℕ} (hd : d.size ≤ binBits H) :
    ramBits ((H : ℤ)+1-d) ≤ (w.env 0).width := by
  have wh := Nat.size_le.mp ((Setup.size_self (H+1)).trans
    (show H+1 ≤ w.width by have := b.wide; omega))
  have wd := Nat.size_le.mp (hd.trans ((bin_le H).trans
    (show H ≤ w.width by have := b.wide; omega)))
  apply data_word
  apply Nat.size_le.mpr
  omega

theorem header_path (b : Bounds w p n H) (e : Entry m p x) :
    ∃ z, Ticket.Path w writes header m z (25 * binBits H + 40) (binReads p x) ∧
      Decoded p x z := by
  obtain ⟨y, f, packed⟩ := packed_path b e
  have ey := e.frame b f.frame
  obtain ⟨s, g, tests⟩ := compare_path b ey packed
  obtain ⟨z, h, out⟩ := layout_path b (ey.frame b g.frame) tests
  have path := f.seq (g.seq h)
  rw [List.append_nil, List.append_nil] at path
  exact ⟨z, path, out⟩

#print axioms header
#print axioms header_path
#print axioms test_width
end CVPRelease.NetFront
