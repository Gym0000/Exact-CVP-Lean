import ExactCVP.ReleaseRectPortsRun

/-!
# The bank supplied by two actual independent allocations

Each pass reserves space for the full group. Only its dense prefixes are
needed by the consumer. The old caller arrays may alias one another.
-/

namespace CVPRelease.RectPorts

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)
open RectSetup (Bank Ports Space Raw Payload)
open Split (IntTable)
open LabelMaterial (Pairs)
open Twice (Cleared Pair selectPairs keepRows)
open Spec (Coeff)
open DualDedup (rows payload advance finish)
open RecoverRows (Region)

/-- Bases supplied by the caller, outside the deduplicator's result. -/
structure Sources where
  coeff : ℕ
  other : ℕ
  shift : ℕ
  scored : ℕ

/-- Address calculation in the specification only. The adapter reads the
published bases directly, including the two separate ID bases. -/
def bank (x : Sources) (F r m : ℕ) : Bank :=
  ⟨x.coeff, payload F r m, payload (advance F r m) r m, x.other, x.shift,
    rows F r, rows (advance F r m) r, x.scored, finish F r m⟩

structure Below (x : Sources) (F q n v m : ℕ) : Prop where
  coeff : Region F x.coeff (q*n)
  other : Region F x.other (v*n)
  shift : Region F x.shift n
  scored : Region F x.scored (v*m)

structure Resident (x : Sources) (F : ℕ) (C : Cleared m n) (A : IntTable q n)
    (Y : IntTable v n) (h : Coeff n) (s : Memory) : Prop where
  space : Below x F q n v m
  caller : Caller x.coeff x.other x.shift x.scored n v m s
  coeff : Edge.TableAt s x.coeff A
  other : Edge.TableAt s x.other Y
  shift : Edge.RowAt s x.shift h
  scored : Edge.TableAt s x.scored (OtherRows.values C Y h)

variable {p : Bank} {n a b v m q : ℕ} {s u z : Memory} {W : Window}
  {C : Twice.Cleared m n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b v} {h : Spec.Coeff n} {H Z : Program} {t y : State}
variable {x : Sources} {F G r j : ℕ} {A : IntTable q n} {Y : IntTable v n}
  {ids : Pairs r q} {ps raw : List (Pair n)} {ys : List (Coeff n)}
  {d : Coeff n} {all : Pairs raw.length q} {B : GroupSlice.Bases}

theorem Below.high (l : Below x F q n v m) : 265 ≤ F :=
  l.shift.high.trans l.shift.start

theorem Below.mono (l : Below x F q n v m) (le : F ≤ G) : Below x G q n v m :=
  ⟨⟨l.coeff.high, l.coeff.bound.trans le⟩, ⟨l.other.high, l.other.bound.trans le⟩,
    ⟨l.shift.high, l.shift.bound.trans le⟩, ⟨l.scored.high, l.scored.bound.trans le⟩⟩

theorem Resident.move (e : Resident x F C A Y h s)
    (low : ∀ i, 134 ≤ i → i < 200 → u i = s i)
    (prior : ∀ i, 265 ≤ i → i < F → u i = s i) (le : F ≤ G) :
    Resident x G C A Y h u := by
  have keep {base len : ℕ} (loc : Region F base len) (i : ℕ) (hi : i ∈ rg base len) :
      u i = s i := by
    have := loc.high
    have := loc.bound
    rw [mem_rg] at hi
    exact prior i (by omega) (by omega)
  exact ⟨e.space.mono le, e.caller.keep low,
    RecoverRows.table_keep e.coeff (keep e.space.coeff),
    RecoverRows.table_keep e.other (keep e.space.other),
    fun i => (keep e.space.shift _ (by rw [mem_rg]; omega)).trans (e.shift i),
    RecoverRows.table_keep e.scored (keep e.space.scored)⟩

theorem Below.layout (l : Below x (finish F r m) q n v m)
    (high : 265 ≤ rows F r) (ha : a ≤ r) (hb : b ≤ r) :
    Space (bank x F r m) n a b v m q := by
  have := Nat.mul_le_mul_right m ha
  have := Nat.mul_le_mul_right m hb
  refine ⟨l.coeff, ⟨?_, ?_⟩, ⟨?_, ?_⟩, apart_disjoint (.inl ?_), l.other, l.shift,
    ⟨high, ?_⟩, ⟨?_, ?_⟩, l.scored⟩
  all_goals simp only [bank, finish, advance, payload, rows, DualDedup.positions] at high ⊢
  all_goals omega

/-- Neither representative function is an input. Both are the source
maps carried by the dense projections in the very same memory. -/
theorem from_group (g : DualDedup.Group F C A h ids ps s)
    (pos : 0 < ps.length) (hy : 0 < ys.length)
    (old : Resident x (finish F r m) C A ys.get h s)
    (high : 265 ≤ rows F r) (tail : Guest.Clean (finish F r m) s) :
    Live (bank x F r m) C g.arrays (RectSetup.rectangle C h ps ys pos hy) h s := by
  have ha := g.mid.length.symm.trans_le (DualDedup.kept_le _)
  have hb := g.delta.length.symm.trans_le (DualDedup.kept_le _)
  exact ⟨old.space.layout high ha hb,
    ⟨old.caller, g.mid.count, g.physical.w.dest, g.physical.w.ids, g.delta.count,
      g.physical.z.dest, g.physical.z.ids, g.physical.next⟩,
    ⟨g.mid.lookup, g.delta.lookup⟩,
    ⟨old.coeff, g.mid.idsAt, g.delta.idsAt, old.other, old.shift,
      g.mid.data, g.delta.data, old.scored⟩, tail⟩

/-- A caller can keep the old arrays below the original frontier. No
initialization of the two allocation regions is needed. -/
theorem after_dual {i k : ℕ} (g : DualDedup.Group F C A h ids ps z)
    (pos : 0 < ps.length) (hy : 0 < ys.length)
    (old : Resident x F C A ys.get h s) (tail : Guest.Clean (finish F r m) s)
    (fr : SameOutside (DualDedup.writes i k F (LabelMaterial.mids C A h ids)
      (LabelMaterial.deltas C A ids)) s z) :
    Live (bank x F r m) C g.arrays (RectSetup.rectangle C h ps ys pos hy) h z := by
  have hi := old.space.high
  have keep := DualDedup.preserved (by omega) fr
  have le := (DualDedup.le_advance F r m).trans (DualDedup.le_advance _ r m)
  exact from_group g pos hy
    (old.move (fun i lo => keep.caller i (by omega)) (fun i lo => keep.prior i (by omega)) le)
    (by unfold rows DualDedup.positions; omega)
    (fun i h => (keep.future i h).trans (tail i h))

/-- A break between the deduplicator and the adapter permits unrelated
writes, including to the old position arrays and unused capacity. -/
def words (p : Bank) (n a b v m q : ℕ) : Finset ℕ :=
  rg p.coeff (q*n) ∪ rg p.mid (a*2) ∪ rg p.diff (b*2) ∪ rg p.other (v*n) ∪
  rg p.shift n ∪ rg p.x (a*m) ∪ rg p.y (b*m) ∪ rg p.z (v*m)

theorem payload_move (e : Payload p C D R h s)
    (same : ∀ i ∈ words p n a b v m q, u i = s i) : Payload p C D R h u := by
  refine ⟨RecoverRows.table_keep e.coeff ?_, e.mid.keep ?_, e.diff.keep ?_,
    RecoverRows.table_keep e.other ?_, ?_, RecoverRows.table_keep e.x ?_,
    RecoverRows.table_keep e.y ?_, RecoverRows.table_keep e.z ?_⟩
  · intro i hi
    exact same _ (by simp only [words, Finset.mem_union, hi, true_or])
  · intro i hi
    exact same _ (by simp only [words, Finset.mem_union, hi, or_true, true_or])
  · intro i hi
    exact same _ (by simp only [words, Finset.mem_union, hi, or_true, true_or])
  · intro i hi
    exact same _ (by simp only [words, Finset.mem_union, hi, or_true, true_or])
  · intro i
    have hi : p.shift+i.val ∈ rg p.shift n := by rw [mem_rg]; omega
    exact (same _ (by simp only [words, Finset.mem_union, hi, or_true, true_or])).trans (e.shift i)
  · intro i hi
    exact same _ (by simp only [words, Finset.mem_union, hi, or_true, true_or])
  · intro i hi
    exact same _ (by simp only [words, Finset.mem_union, hi, or_true, true_or])
  · intro i hi
    exact same _ (by simp only [words, Finset.mem_union, hi, or_true])

def reads : Finset ℕ := {22,165,174,175,176,177,178,179,217,221,234,235,236,237}

theorem Live.resume (e : Live p C D R h s)
    (low : ∀ i ∈ reads, u i = s i)
    (same : ∀ i ∈ words p n a b v m q, u i = s i)
    (tail : Guest.Clean p.free u) : Live p C D R h u := by
  refine ⟨e.space, ⟨?_, ?_⟩, e.represents, payload_move e.data same, tail⟩
  · cases e.args.caller
    constructor <;> rw [low _ (by decide)] <;> assumption
  · cases e.args.dual
    constructor <;> rw [low _ (by decide)] <;> assumption

#print axioms bank
#print axioms Below.layout
#print axioms from_group
#print axioms after_dual
#print axioms Live.resume

end CVPRelease.RectPorts
