import ExactCVP.ReleaseOriginalCastLaw

/-!
# Entry to the original layer from one set of resident data

All addresses and table widths in the input predicate refer to the caller's
rank. The bound on the cache end follows from its positive last word.
-/
namespace CVPRelease.OriginalCast

open LinftySVP.Algorithm (Memory State)
open Spec (Basis)
open SpineLaw (Rows rank)
open PickScan (Fraction)
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {m n d a f g ch G : ℕ} {B : Basis m n} {t : Fin m → ℚ} {q : ℚ}
    {C : Rows (rank B q)} {s : State} {p : Fraction}

def seed (u : Memory) : Fraction := ⟨u 171, u 172⟩

abbrev Room (hd : 15*d ≤ n) (B : Basis m n) (q : ℚ) (a f G : ℕ)
    (C : Rows (rank B q)) (p : Fraction) :=
  LayerTables.Context (args B q d a f) p G (child (widen hd) B q C).length m
    (cut (widen hd) B q)

abbrev Entry (hd : 15*d ≤ n) (B : Basis m n) (t : Fin m → ℚ)
    (q : ℚ) (a f g ch : ℕ) (C : Rows (rank B q)) (p : Fraction) (s : State) :=
  LayerScale.Feed (args B q d a f) (columns (widen hd) B t) (rhs B t)
    (Twice.inputDen B t) g ch (cut (widen hd) B q) (child (widen hd) B q C) p s

/-- Raw controller, scalar and table words at the point of call. There is
no condition on register 148 or on the contents of the scratch registers.
The child pointer may address a zero-length bank. -/
structure Input (B : Basis m n) (t : Fin m → ℚ) (q : ℚ) (d a f g ch G : ℕ)
    (C : Rows (rank B q)) (s : State) : Prop where
  live : s.halted = false
  descriptor : WordsAt s.mem 140 [n,n,d,a,(Projector.step B q n).index,4,f,0]
  ambient : s.mem 160 = (m:ℤ)
  base : s.mem 167 = (ch:ℤ)
  count : s.mem 168 = (C.length:ℤ)
  num : 0 < s.mem 171
  den : 0 < s.mem 172
  value : (s.mem 171:ℚ) / s.mem 172 = q
  atCut : s.mem 174 = ((Projector.step B q n).cut.val:ℤ)
  cols : s.mem 180 = (g:ℤ)
  scale : s.mem 181 = s.mem (CacheRAM.denominator G n)
  addr : s.mem 184 = (G:ℤ)
  high : 265 ≤ f
  cacheHigh : 257 < G
  layout : WindowTable.Layout g ch f m n (Projector.step B q n).cut.val C.length
  packed : GramRAM.Packed s.mem g (GramScale.columns B t) (GramScale.rhs B t)
  cells : CacheRAM.Materialized G (LevelReuse.prepare B t) s.mem
  rows : Edge.TableAt s.mem ch C.get
  clean : Guest.Clean f s.mem

theorem descriptor_iff (u : Memory) (B : Basis m n) (q : ℚ) (d a f : ℕ) :
    WordsAt u 140 [n,n,d,a,(Projector.step B q n).index,4,f,0] ↔
      ForestArgs.Input (args B q d a f) u := by
  simp only [wordsAt_cons,wordsAt_nil,and_true]
  constructor
  · rintro ⟨b,c,h,j,k,l,v,w⟩
    exact ⟨b,c,h,j,k,l,v,w⟩
  · intro h
    exact ⟨h.rank,h.current,h.depth,h.exponent,h.index,h.confidence,h.pointer,h.mode⟩

namespace Input
variable (h : Input B t q d a f g ch G C s)
include h

theorem header : ForestArgs.Input (args B q d a f) s.mem :=
  (descriptor_iff ..).mp h.descriptor

theorem positive : 0 < q := by
  rw [← h.value]
  exact div_pos (Int.cast_pos.mpr h.num) (Int.cast_pos.mpr h.den)

theorem fraction : PickScan.Represents (seed s.mem) q ∧ 0 < (seed s.mem).num :=
  ⟨⟨h.num.le,h.den,h.value⟩,h.num⟩

theorem common : s.mem 181 = Twice.inputDen B t ∧ 0 < s.mem 181 :=
  ⟨h.scale.trans h.cells.den, h.cells.positive.trans_eq (h.scale.trans h.cells.den).symm⟩

theorem cacheEnd : G + CacheRAM.cells n ≤ f :=
  ChartPack.below_frontier h.cells h.clean

theorem context (hd : 15*d ≤ n) : Room hd B q a f G C (seed s.mem) := by
  refine ⟨cut_le (widen hd) B q, h.high, h.cacheHigh, ?_⟩
  change G + CacheRAM.cells (width n d) ≤ f
  rw [widen hd]
  exact h.cacheEnd

theorem feed (hn : 0 < n) (hd : 15*d ≤ n) :
    Entry hd B t q a f g ch C (seed s.mem) s := by
  let e := widen hd
  refine ⟨ForestArgs.list_valid hn hd, e.symm, cut_le e B q, h.header, rfl, rfl,
    h.ambient, h.cols, ?_, ?_, h.common.1, h.base, OriginalCast.layout e h.layout,
    OriginalCast.packed e h.packed, table e h.rows, h.clean, h.live⟩
  · exact h.atCut.trans (congrArg Nat.cast (cut_eq e B q).symm)
  · exact h.count.trans (congrArg Nat.cast (child_length e C).symm)

/-- In particular, the wire at 144 is already the index required at
the widened type, and 184 points to exactly its prepared cache. -/
theorem wired (hd : 15*d ≤ n) :
    let e := widen hd
    let A := basis e B
    s.mem 144 = ((Projector.step A q n).index:ℤ) ∧
    s.mem 174 = ((cut e B q):ℤ) ∧
    s.mem 181 = Twice.inputDen A t ∧ s.mem 184 = (G:ℤ) ∧
    CacheRAM.Materialized G (LevelReuse.prepare A t) s.mem ∧
    Edge.TableAt s.mem ch (child e B q C).get := by
  intro e A
  refine ⟨h.header.index.trans (congrArg Nat.cast (index_eq e B q)),
    h.atCut.trans (congrArg Nat.cast (cut_eq e B q).symm),
    h.common.1.trans (congrArg Nat.cast (scale_eq e B t).1.symm), h.addr, ?_, table e h.rows⟩
  exact (canonical e B t) ▸ materialized e h.cells

end Input

#print axioms Input
#print axioms descriptor_iff
#print axioms Input.common
#print axioms Input.context
#print axioms Input.feed
#print axioms Input.wired
end CVPRelease.OriginalCast
