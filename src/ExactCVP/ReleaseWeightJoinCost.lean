import ExactCVP.ReleaseWeightJoinSeries

/-! # Explicit address, operand, instruction and footprint bounds -/

namespace CVPRelease.WeightJoin

open LinftySVP.Algorithm (Memory bits addressBits State Program Instr run instructionCost space init)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open WeighAll (Fraction)
open Spec (Basis Coeff)

/-- The physical footprint has a fixed low part and five words per candidate. -/
theorem writes_card (o N : ℕ) (high : 258 ≤ o) : (writes o N).card = 36 + 5*N := by
  let low := rg 20 17 ∪ rg 47 2 ∪ rg 200 4 ∪ rg 210 7 ∪ rg 220 5 ∪ {256}
  have eq : writes o N = low ∪ rg o (5*N) := by
    ext i
    simp only [mem_writes, low, Finset.mem_union, mem_rg, Finset.mem_singleton, limit, sums,
      weights, pairs]
    omega
  have apart : Disjoint low (rg o (5*N)) := by
    apply Finset.disjoint_left.mpr
    simp only [low, Finset.mem_union, mem_rg, Finset.mem_singleton]
    intro i h1 h2
    omega
  have count : low.card = 36 := by decide
  rw [eq, Finset.card_union_of_disjoint apart, count]
  simp [rg]

/-- Magnitude budget, written as a quartic in the combined input widths. -/
def quartic (x : ℕ) :=
  4096 * (2*x+8)^2 + 10*(x+1) + (4096 * (2*x+8)^2 + 20*(x+1) + 2)^2 + 1

theorem width_eq (w m h e f b : ℕ) :
    width w m h e f b = quartic (2 * max (4*w+2*h.size+m.size+2) (2*e) + f + 1 + b) := by
  have key : ScoreRAM.scoreWidth w m h = 4*w+2*h.size+m.size+2 := by
    unfold ScoreRAM.scoreWidth ScoreRAM.dotWidth
    omega
  rw [width, WeighAll.width_eq, pairWidth, key]
  rfl

/-- The larger of the exclusive memory end and the absolute return PC. -/
def addrWidth (p m h N pc : ℕ) :=
  addressBits (max (limit (scoreBase p m h N) N) (pc+261))

def wordBound (p m h N w e f b pc : ℕ) :=
  width w m h e f b + addrWidth p m h N pc + 2

def unitCost (p m h N w e f b pc : ℕ) :=
  1 + 3*addrWidth p m h N pc + (wordBound p m h N w e f b pc + 1)^2

def budget (p m h N w e f b pc : ℕ) :=
  unitCost p m h N w e f b pc * ticks m h N b

theorem window_width (p m h N w e f b pc : ℕ) :
    ((window (scoreBase p m h N) N w m h e f b).env (pc+261)).width =
      wordBound p m h N w e f b pc := rfl

theorem unit_eq (p m h N w e f b pc : ℕ) :
    (window (scoreBase p m h N) N w m h e f b).unit (pc+261) =
      unitCost p m h N w e f b pc := rfl

theorem product_size (x y : ℕ) : (x*y).size ≤ x.size+y.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self x) (Nat.lt_size_self y)

/-- The memory and code addresses contribute only their bit lengths.
The absolute start PC is unrestricted. -/
theorem addr_le (p m h N pc : ℕ) :
    addrWidth p m h N pc ≤ p.size + m.size + h.size + N.size + pc.size + 9 := by
  let a := p.size + m.size + h.size + N.size + pc.size
  have hp : p < 2^a := Nat.size_le.mp (by unfold a; omega)
  have hm : m < 2^a := Nat.size_le.mp (by unfold a; omega)
  have hn : N < 2^a := Nat.size_le.mp (by unfold a; omega)
  have px : m*h < 2^a := Nat.size_le.mp ((product_size ..).trans (by unfold a; omega))
  have pz : N*h < 2^a := Nat.size_le.mp ((product_size ..).trans (by unfold a; omega))
  have ht : pc < 2^a := Nat.size_le.mp (by unfold a; omega)
  change (max (limit _ _) _).size ≤ a+9
  apply Nat.size_le.mpr
  rw [limit_eq, pow_add, show (2 : ℕ)^9 = 512 from rfl]
  omega

/-- A polynomial with the length of the table appearing linearly outside its bit width. -/
def polynomial (p m h N w e f b pc : ℕ) :=
  let A := p.size + m.size + h.size + N.size + pc.size + 9
  let x := 2 * (4*w+2*h.size+m.size+2+2*e) + f + 1 + b
  (1 + 3*A + (quartic x + A + 3)^2) * (N * (m*(10*h+17) + 201*b + 596) + 53)

theorem budget_le (p m h N w e f b pc : ℕ) :
    budget p m h N w e f b pc ≤ polynomial p m h N w e f b pc := by
  have addr := addr_le p m h N pc
  have mono : Monotone quartic := by
    intro x y le
    unfold quartic
    gcongr
  have wide : width w m h e f b ≤ quartic (2 * (4*w+2*h.size+m.size+2+2*e) + f + 1 + b) := by
    rw [width_eq]
    apply mono
    omega
  rw [budget, ticks_eq]
  unfold polynomial unitCost wordBound
  dsimp only
  apply Nat.mul_le_mul_right
  exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)

#print axioms width
#print axioms window
#print axioms ticks
#print axioms budget
#print axioms polynomial
#print axioms writes_card
#print axioms width_eq
#print axioms window_width
#print axioms unit_eq
#print axioms product_size
#print axioms addr_le
#print axioms budget_le
end CVPRelease.WeightJoin
