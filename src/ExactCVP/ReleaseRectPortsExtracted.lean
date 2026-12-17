import ExactCVP.ReleaseRectPortsGroup

/-!
# Recovering the live adapter input from the real extraction breakpoint

The group and its order come from the original occurrence stream.
The four caller tables can be present before extraction. Neither pass
needs a clean allocation, only the tail above both reservations is clean.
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

variable {p : Bank} {n a b v m q : ℕ} {s u z : Memory} {W : Window}
  {C : Twice.Cleared m n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b v} {h : Spec.Coeff n} {H Z : Program} {t y : State}
variable {x : Sources} {F G r j : ℕ} {A : IntTable q n} {Y : IntTable v n}
  {ids : Pairs r q} {ps raw : List (Pair n)} {ys : List (Coeff n)}
  {d : Coeff n} {all : Pairs raw.length q} {B : GroupSlice.Bases}

/-- All actual extraction writes are between the old caller data and
the base of the first deduplication. -/
def Between (G F : ℕ) (B : GroupSlice.Bases) (r m : ℕ) : Prop :=
  ∀ i ∈ GroupSlice.outputs B r m, G ≤ i ∧ i < F

theorem between (loW : G ≤ B.outW) (loZ : G ≤ B.outZ) (loIDs : G ≤ B.outIDs)
    (hi : DualDedup.Layout B.outW B.outZ B.outIDs F r m) : Between G F B r m := by
  have := hi.mid.bound
  have := hi.delta.bound
  have := hi.pairs.bound
  intro i mem
  simp only [GroupSlice.outputs, Finset.mem_union, mem_rg] at mem
  omega

theorem from_extracted (o : DualDedup.Extracted W B F j raw d C A h all s z)
    (hy : 0 < ys.length) (old : Resident x G C A ys.get h s)
    (le : G ≤ F) (sep : Between G F B (GroupSlice.positions raw d).length m)
    (tail : Guest.Clean (finish F (GroupSlice.positions raw d).length m) s) :
    let loc := bank x F (GroupSlice.positions raw d).length m
    let R := RectSetup.rectangle C h (selectPairs raw d) ys o.positive hy
    R.Compatible ∧ Live loc C o.result.arrays R h z := by
  obtain ⟨u, k, _, first, tr, _⟩ := o.breakpoint
  have hi := old.space.high
  have keep (i : ℕ) (low : 134 ≤ i) (safe : i < 200 ∨ 265 ≤ i)
      (outside : i < G ∨ F ≤ i) : u i = s i := by
    have miss : i ∉ GroupSlice.outputs B (GroupSlice.positions raw d).length m :=
      fun hit => by have := sep _ hit; omega
    exact first.frame i (by simp only [GroupSlice.mem_writes, miss, or_false]; omega)
  have resident : Resident x F C A ys.get h u :=
    old.move (fun i lo up => keep i lo (.inl up) (.inl (by omega)))
      (fun i lo up => keep i (by omega) (.inr lo) (.inl up)) le
  have cap : F ≤ finish F (GroupSlice.positions raw d).length m :=
    (DualDedup.le_advance ..).trans (DualDedup.le_advance ..)
  have clean : Guest.Clean (finish F (GroupSlice.positions raw d).length m) u :=
    fun i up => (keep i (by omega) (.inr (by omega)) (.inr (by omega))).trans (tail i up)
  exact ⟨(o.rectangle ys hy).1, after_dual o.result o.positive hy resident clean tr.path.frame⟩

/-- Immediate placement at the return from the two passes. The selected
occurrence stream and both lengths are derived from the extraction. -/
theorem extracted_placed (o : DualDedup.Extracted W B F j raw d C A h all s t.mem)
    (hy : 0 < ys.length) (old : Resident x G C A ys.get h s)
    (le : G ≤ F) (sep : Between G F B (GroupSlice.positions raw d).length m)
    (tail : Guest.Clean (finish F (GroupSlice.positions raw d).length m) s)
    (live : t.halted = false) (here : Guest.Placed H t.pc (code t.pc)) :
    let is := GroupSlice.positions raw d
    let loc := bank x F is.length m
    let R := RectSetup.rectangle C h (selectPairs raw d) ys o.positive hy
    let D := o.result.arrays
    R.Compatible ∧ ∃ y, Return H loc C D R h t y ∧ Raw loc C D R h y.mem ∧
      (∀ i, D.mid i = all (is.get (o.result.mid.source i))) ∧
      (∀ i, D.diff i = all (is.get (o.result.delta.source i))) ∧
      y.mem 127 = t.mem 235 ∧ y.mem 128 = t.mem 22 ∧
      y.mem 122 = t.mem 237 ∧ y.mem 123 = t.mem 221 ∧
      y.mem 126 = t.mem 234 ∧ y.mem 131 = t.mem 236 ∧ y.mem 132 = t.mem 217 := by
  obtain ⟨ok, e⟩ := from_extracted o hy old le sep tail
  obtain ⟨y, ret⟩ := placed e live here
  have out := ret.raw.ports
  have src := e.args.dual
  exact ⟨ok, y, ret, ret.raw, fun _ => rfl, fun _ => rfl,
    out.lenX.trans src.lenX.symm, out.lenY.trans src.lenY.symm,
    out.mid.trans src.mid.symm, out.diff.trans src.diff.symm,
    out.free.trans src.free.symm, out.x.trans src.x.symm, out.y.trans src.y.symm⟩

/-- Once the adapter has returned, the old count in 22 can be destroyed.
Only the new ports, the eight dense arrays and the clean tail matter. -/
theorem Return.later (e : Return H p C D R h t y)
    (low : ∀ i, 120 ≤ i → i < 134 → u i = y.mem i)
    (same : ∀ i ∈ words p n a b v m q, u i = y.mem i)
    (tail : Guest.Clean p.free u) : Raw p C D R h u := by
  refine ⟨e.raw.space, ?_, e.raw.represents, payload_move e.raw.data same, tail⟩
  cases e.raw.ports
  constructor <;> rw [low _ (by decide) (by decide)] <;> assumption

/-- In particular any operations confined to the other low registers,
including register 22, can intervene before the rectangular call. -/
theorem Return.scratch (e : Return H p C D R h t y)
    (low : ∀ i, 120 ≤ i → i < 134 → u i = y.mem i)
    (high : ∀ i ≥ 265, u i = y.mem i) : Raw p C D R h u := by
  have data := e.raw.data.keep e.raw.space (u := u) (fun i hi _ => high i hi)
  refine ⟨e.raw.space, ?_, e.raw.represents, data,
    fun i hi => (high i (e.raw.space.high.trans hi)).trans (e.raw.clean i hi)⟩
  cases e.raw.ports
  constructor <;> rw [low _ (by decide) (by decide)] <;> assumption

#print axioms between
#print axioms from_extracted
#print axioms extracted_placed
#print axioms Return.later
#print axioms Return.scratch

end CVPRelease.RectPorts
