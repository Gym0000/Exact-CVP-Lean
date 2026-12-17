import ExactCVP.ReleaseWeightFrameRuns

/-! # An additive allocation and a numeric per-child polynomial

The cap uses dimensions and the bit lengths of addresses and signed inputs.
The original rank enters through the precision computed by the scalar code.
-/

namespace CVPRelease.WeightFrame

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open Spec (Basis Coeff)
open WindowTable (Layout Input variance rawBits base next joined joinedTicks joinedWindow Built)
open WeightJoin (rowBase scoreBase sums limit)

open WindowTable (addressPoly unitPoly joinedWidth joinedStepPoly)
variable {W : Window} {v u : Memory} {a c f m l k n N w e Y B : ℕ}
    {X : Data m l} {y : Column m} {D : ℤ} {xs : List (Coeff (l-k))}
    {A : Basis m l} {t : Fin m → ℚ} {Q : ℚ}

def addr (a m l L pc : ℕ) := addressPoly a m l L pc + 1
def stepPoly (m l n L B : ℕ) := joinedStepPoly m l n L B + 10
def feePoly (a m l n L w e Y B pc : ℕ) :=
  unitPoly (addr a m l L pc) (joinedWidth m l n L w e Y B) * stepPoly m l n L B

def fee (f : ℕ) (X : Data m l) (y : Column m) (D : ℤ) (k : ℕ)
    (xs : List (Coeff (l-k))) (n : ℕ) (s : State) :=
  (xs.length+1) * feePoly f.size m l n xs.length.size (ScaledWeights.basisBits X y)
    (bits D) (WeightJoin.tableBits xs.get) (rawBits s.mem) s.pc.size

theorem addr_le (f m l k N pc : ℕ) :
    (max (limit (next f m l k N) N + l) (pc+466)).size ≤ addr f.size m l N.size pc.size := by
  have h := Nat.size_le.mp (WindowTable.address_le f m l k N pc)
  apply Nat.size_le.mpr
  rw [addr, pow_succ]
  omega

theorem ticks_le (m n N B : ℕ) (hk : k ≤ l) :
    ticks m l k N n B ≤ (N+1)*stepPoly m l n N.size B := by
  have bound := WindowTable.joined_ticks_le m n N B hk
  rw [stepPoly, Nat.mul_add (N+1), Nat.succ_mul N 10, ticks]
  split <;> omega

theorem fee_le (f m n N w e Y B pc : ℕ) (hk : k ≤ l) :
    (joinedWindow f m l k N n w e Y B).unit (pc+466) * ticks m l k N n B ≤
      (N+1)*feePoly f.size m l n N.size w e Y B pc.size := by
  rw [feePoly, Nat.mul_left_comm (N+1)]
  apply Nat.mul_le_mul _ (ticks_le m n N B hk)
  change unitPoly (max (limit (next f m l k N) N + l) (pc+466)).size
    (joinedWidth m l n N.size w e Y B) ≤ _
  have h := addr_le f m l k N pc
  unfold unitPoly
  gcongr

/-- An external counter-width reservation can be used without paying for
the full reserved number of children. -/
theorem fee_mono {L L' a' w' e' Y' B' pc pc' : ℕ} (ha : a ≤ a') (hL : L ≤ L')
    (hw : w ≤ w') (he : e ≤ e') (hY : Y ≤ Y') (hb : B ≤ B') (hp : pc ≤ pc') :
    feePoly a m l n L w e Y B pc ≤ feePoly a' m l n L' w' e' Y' B' pc' := by
  have g : GramActual.field m l w ≤ GramActual.field m l w' := by
    unfold GramActual.field
    gcongr
  have prec : WindowTable.precisionPoly L n ≤ WindowTable.precisionPoly L' n := by
    unfold WindowTable.precisionPoly
    gcongr
  have q : Monotone WeightJoin.quartic := by
    intro i j h
    unfold WeightJoin.quartic
    gcongr
  have width : joinedWidth m l n L w e Y B ≤ joinedWidth m l n L' w' e' Y' B' := by
    unfold joinedWidth WindowTable.width
    dsimp only
    apply Nat.add_le_add
    · gcongr
    · apply q
      gcongr
  unfold feePoly unitPoly addr addressPoly stepPoly joinedStepPoly WindowTable.stepPoly
  gcongr

/-- One linear factor. Even for stride zero the actual count fits in
the address width of the output, since each ID gets five high words. -/
theorem pointer_fee (f m l k n N w e Y B pc : ℕ) :
    (N+1)*feePoly f.size m l n N.size w e Y B pc.size ≤
      (N+1)*feePoly f.size m l n (frontier f m l k N).size w e Y B pc.size := by
  have hi : N ≤ frontier f m l k N := by
    have := (capacity f m l k N).2.2.1
    omega
  exact Nat.mul_le_mul_left _ (fee_mono le_rfl (Nat.size_le_size hi)
    le_rfl le_rfl le_rfl le_rfl le_rfl)

theorem forest_fee {b : ℕ} (h : N ≤ ForestCost.rows n b (l-k)) (a m w e Y B pc : ℕ) :
    (N+1)*feePoly a m l n N.size w e Y B pc ≤
      (N+1)*feePoly a m l n (ForestCost.indexCap n b (l-k)) w e Y B pc := by
  have hL := ForestCost.bits_le h
  rw [ScalarBounds.bits_eq_size] at hL
  exact Nat.mul_le_mul_left _ (fee_mono le_rfl hL le_rfl le_rfl le_rfl le_rfl le_rfl)

/-- A bound on the number of distinct destinations, including the low bank.
The high portion is exactly the allocation, even for an empty table. -/
theorem writes_card (hf : 257 < f) :
    (writes f m l k N).card = 77 + allocation m l k N := by
  let low := saveWrites ∪ ((rg 20 29 ∪ rg 200 40 ∪ {256}) ∪ portWrites)
  have eq : writes f m l k N = low ∪ rg f (allocation m l k N) := by
    ext i
    simp only [writes, scratch, low, frontier, Finset.mem_union, mem_rg, Finset.mem_Ico]
    tauto
  have sep : Disjoint low (rg f (allocation m l k N)) := by
    apply Finset.disjoint_left.mpr
    simp only [low, saveWrites, portWrites, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, mem_rg]
    intro i hi
    omega
  have parts : low = ((saveWrites ∪ portWrites) ∪ {256}) ∪ (rg 20 29 ∪ rg 200 40) := by
    ext i
    simp only [low, Finset.mem_union]
    tauto
  have bank : Disjoint ((saveWrites ∪ portWrites) ∪ {256}) (rg 20 29 ∪ rg 200 40) := by
    apply Finset.disjoint_left.mpr
    simp only [saveWrites, portWrites, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, mem_rg]
    intro i hi
    omega
  have apart : Disjoint (rg 20 29) (rg 200 40) := apart_disjoint (.inl (by decide))
  rw [eq, Finset.card_union_of_disjoint sep, parts, Finset.card_union_of_disjoint bank,
    Finset.card_union_of_disjoint apart, show ((saveWrites ∪ portWrites) ∪ {256}).card = 8 by decide]
  simp [rg]

#print axioms addr_le
#print axioms ticks_le
#print axioms fee_le
#print axioms fee_mono
#print axioms pointer_fee
#print axioms forest_fee
#print axioms writes_card

end CVPRelease.WeightFrame
