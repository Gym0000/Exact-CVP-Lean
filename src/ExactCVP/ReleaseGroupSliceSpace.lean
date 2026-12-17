import ExactCVP.ReleaseGroupSliceHandoff

/-! # Local bit cost, exact footprint and a consecutive layout -/

namespace CVPRelease.GroupSlice

open LinftySVP.Algorithm (Memory Program State)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open Split (IntTable)
open Twice (Pair selectPairs)
open TileRows (chosen)
open LabelMaterial (Pairs)

variable {W : Window} {s v : Memory} {u r g m n k c a j w sorted desc tab stop b : ℕ}
  {B : Bases} {P : Program} {t : State}

/-- Only the actual output prefixes are in the write set. -/
theorem writes_card (l : Layout W B r g m c) (room : k ≤ c) :
    (writes B k m).card = 16 + k*(2*m+2) := by
  have small := rg_mono (p := B.outW) (Nat.mul_le_mul_right m room)
  have other := rg_mono (p := B.outZ) (Nat.mul_le_mul_right m room)
  have pairs := rg_mono (p := B.outIDs) (Nat.mul_le_mul_right 2 room)
  have left := Finset.disjoint_union_right.mpr
    ⟨l.wz.mono small other, l.wi.mono small pairs⟩
  have low : Disjoint (headRegs ∪ copyRegs) (outputs B k m) := by
    refine Finset.disjoint_left.mpr fun i hi ho => ?_
    have := l.outHigh ho
    rw [Finset.mem_union, mem_headRegs, mem_copyRegs] at hi
    omega
  rw [writes, bodyWrites, ← Finset.union_assoc, Finset.card_union_of_disjoint low,
    show (headRegs ∪ copyRegs).card = 16 by decide, outputs,
    Finset.card_union_of_disjoint left, Finset.card_union_of_disjoint (l.zi.mono other pairs)]
  simp [rg]
  ring

theorem Preserved.tails (fr : Preserved B r g m k s v)
    (l : Layout W B r g m c) (room : k ≤ c) :
    (∀ i, k*m ≤ i → i < c*m → v (B.outW+i) = s (B.outW+i)) ∧
    (∀ i, k*m ≤ i → i < c*m → v (B.outZ+i) = s (B.outZ+i)) ∧
    (∀ i, k*2 ≤ i → i < c*2 → v (B.outIDs+i) = s (B.outIDs+i)) := by
  have wz := Finset.disjoint_left.mp l.wz
  have wi := Finset.disjoint_left.mp l.wi
  have zi := Finset.disjoint_left.mp l.zi
  have d := Nat.mul_le_mul_right m room
  have p := Nat.mul_le_mul_right 2 room
  have := l.outW.high
  have := l.outZ.high
  have := l.outIDs.high
  refine ⟨?_, ?_, ?_⟩
  · intro i lo hi
    have mem : B.outW+i ∈ rg B.outW (c*m) := mem_rg.mpr (by omega)
    have hz := wz mem
    have hp := wi mem
    apply fr.caller _ (by omega)
    simp only [outputs, Finset.mem_union, mem_rg] at hz hp ⊢
    omega
  · intro i lo hi
    have mem : B.outZ+i ∈ rg B.outZ (c*m) := mem_rg.mpr (by omega)
    have hw := Finset.disjoint_right.mp l.wz mem
    have hp := zi mem
    apply fr.caller _ (by omega)
    simp only [outputs, Finset.mem_union, mem_rg] at hw hp ⊢
    omega
  · intro i lo hi
    have mem : B.outIDs+i ∈ rg B.outIDs (c*2) := mem_rg.mpr (by omega)
    have hw := Finset.disjoint_right.mp l.wi mem
    have hz := Finset.disjoint_right.mp l.zi mem
    apply fr.caller _ (by omega)
    simp only [outputs, Finset.mem_union, mem_rg] at hw hz ⊢
    omega

/-- A gap-free allocation, with the descriptor array sized to g. -/
def adjacent (a r g m c : ℕ) : Bases :=
  let delta := a+r*m
  let pairs := delta+r*m
  let sorted := pairs+r*2
  let desc := sorted+r
  let outW := desc+2*g
  let outZ := outW+c*m
  ⟨a, delta, pairs, sorted, desc, outW, outZ, outZ+c*m⟩

theorem Layout.adjacent_layout (hi : 256 < a)
    (endpt : a+2*(r*m)+3*r+2*g+2*(c*m)+2*c ≤ W.hi) :
    Layout W (adjacent a r g m c) r g m c := by
  refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩,
    ?_, ?_, ?_, ?_⟩ <;>
    simp only [Finset.disjoint_left, sources, outputs, Finset.mem_union, mem_rg, adjacent] <;>
    intros <;> omega

/-- Exclusive high addresses of the five read regions and three writes. -/
def top (B : Bases) (r g m c : ℕ) :=
  max (max (B.mid+r*m) (B.delta+r*m))
    (max (max (B.pairs+r*2) (B.sorted+r))
      (max (B.desc+2*g) (max (max (B.outW+c*m) (B.outZ+c*m)) (B.outIDs+c*2))))

def meter (hi w : ℕ) : Window := ⟨258, hi, w, by decide⟩

/-- Reprice using only the active output extent, even when the caller
has an oversized window and reserves full raw-count output capacities. -/
theorem Layout.localize (l : Layout W B r g m c) (room : k ≤ c) (w : ℕ) :
    Layout (meter (top B r g m k) w) B r g m k := by
  have le := Nat.mul_le_mul_right m room
  have ids := Nat.mul_le_mul_right 2 room
  refine ⟨⟨l.mid.high, ?_⟩, ⟨l.delta.high, ?_⟩, ⟨l.pairs.high, ?_⟩, ⟨l.sorted.high, ?_⟩,
    ⟨l.desc.high, ?_⟩, ⟨l.outW.high, ?_⟩, ⟨l.outZ.high, ?_⟩, ⟨l.outIDs.high, ?_⟩,
    l.free.mono_right (outputs_mono room), l.wz.mono (rg_mono le) (rg_mono le),
    l.wi.mono (rg_mono le) (rg_mono ids), l.zi.mono (rg_mono le) (rg_mono ids)⟩ <;>
    simp only [meter, top] <;> omega

variable {raw : List (Pair n)} {f : Fin raw.length → ℕ}
  {lb : LabelMaterial.Bases} {o : Destinations} {A : IntTable u n} {h : Coeff n}
  {ids : Pairs raw.length u} {C : Twice.Cleared m n}

/-- Local pricing at an arbitrary live PC. The only contribution of
unselected records to the price is through the address bit width. -/
theorem after_order_priced (hj : j < (chosen raw).length)
    (order : GroupOrder.Result lb.label sorted tab stop desc b f t.mem)
    (mat : LabelMaterial.Result lb C A h ids t.mem) (rep : Represents raw A ids)
    (req : Request o j t.mem)
    (l : Layout W (connect lb sorted desc o) raw.length (chosen raw).length m raw.length)
    (bd : LabelMaterial.Bounds w C A h) (live : t.halted = false) (code : At P t.pc (program t.pc)) :
    let B := connect lb sorted desc o
    let d := (chosen raw)[j]
    let k := (selectPairs raw d).length
    let H := top B raw.length (chosen raw).length m k
    ∃ z, Returned (meter H (width u n w)) (t.pc+101) B raw.length (chosen raw).length m k P t z ∧
      Delivered B raw j d C A h ids t.mem z.mem ∧
      z.time ≤ t.time + timeBound k m (width u n w) (max H (t.pc+101)).size := by
  let B := connect lb sorted desc o
  have hand := common_handoff mat order rep
  have sl := handoff_slice (B := B) hand hj
  have lay := l.localize (positions_le raw (chosen raw)[j]) (width u n w)
  have fit : width u n w ≤ ((meter (top B raw.length (chosen raw).length m
      (positions raw (chosen raw)[j]).length) (width u n w)).env 0).width := by
    simp only [meter, Window.env]
    omega
  obtain ⟨z, ret, post, _⟩ := groupSlice_placed lay le_rfl
    (material_args mat order.slots.sorted.saved.args.dest order.dest req)
    (material_tables mat sorted desc o) sl (material_fits bd fit) live code le_rfl
  rw [positions_length] at ret
  exact ⟨z, ret, ⟨recover post.toCopied sl.positive rep, post⟩, ret.priced⟩

#print axioms writes_card
#print axioms Preserved.tails
#print axioms adjacent
#print axioms top
#print axioms meter
#print axioms after_order_priced

end CVPRelease.GroupSlice
