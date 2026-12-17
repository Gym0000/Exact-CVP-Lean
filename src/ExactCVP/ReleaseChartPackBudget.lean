import ExactCVP.ReleaseChartPackPlaced

/-! # Explicit polynomial bounds, with bit lengths for both cursors -/

namespace CVPRelease.ChartPack

open LinftySVP.Algorithm (Memory bits addressBits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open Edge (ExactRun)

variable {d r c : ℕ} {a : Plan d r c} {C : Cache (15*d+r)} {W : Window}
    {s u : Memory}

/-- b counts the two raw input words and one sign allowance, w measures
the cache. All of these budgets are independent of any binary map. -/
def stepBudget (l J b w : ℕ) :=
  99 + 12*b + 5*J + l*(8*l + 104*(w+b+J+16) + 120)
def widthBudget (l n J b w : ℕ) :=
  4*(w+b+J+16) + 6*n^3 + l + 91 + 3*n
def addrBudget (l J cursor pcBits : ℕ) :=
  cursor + pcBits + l*l + 4*l + J + 17
def priceBudget (l n J b w cursor pcBits : ℕ) :=
  let A := addrBudget l J cursor pcBits
  1 + 3*A + (widthBudget l n J b w + A + 3)^2
def timeBudget (l n J b w cursor pcBits : ℕ) :=
  priceBudget l n J b w cursor pcBits * stepBudget l J b w
def Plan.cost (a : Plan d r c) (C : Cache (15*d+r)) (pc : ℕ) :=
  timeBudget (15*d+r) a.nOrig a.J a.rawBits (cacheBits C) (ScalarBounds.bits a.F)
    (ScalarBounds.bits pc)

theorem ticks_eq (a : Plan d r c) (C : Cache (15*d+r)) :
    ticks a C = 99 + 12*a.rawBits + 5*a.shape.exponent +
      c*(8*(15*d+r) + 104*a.H C + 120) := by
  rw [ticks,entryTicks,normTicks,copyTicks,GramRAM.copyTicks,GramRAM.copyTicks,diagTicks,
    powerTicks,VarianceRAM.ticks_eq]
  ring

theorem fee_eq (a : Plan d r c) (C : Cache (15*d+r)) (pc : ℕ) :
    let A := addressBits (max (a.window C).hi (pc+231))
    fee a C pc = (1 + 3*A + ((a.window C).width+A+3)^2) *
      (99 + 12*a.rawBits + 5*a.shape.exponent + c*(8*(15*d+r) + 104*a.H C + 120)) := by
  rw [fee,MatVec.price_eq,ticks_eq]

theorem ticks_le (a : Plan d r c) (C : Cache (15*d+r)) :
    ticks a C ≤ stepBudget (15*d+r) a.J a.rawBits (cacheBits C) := by
  rw [ticks_eq,stepBudget]
  have exp : a.shape.exponent ≤ a.J := a.shape.exp_le
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ a.hk)

theorem width_le (a : Plan d r c) (C : Cache (15*d+r)) :
    (a.window C).width ≤ widthBudget (15*d+r) a.nOrig a.J a.rawBits (cacheBits C) := by
  have := a.hk
  simp only [Plan.window,VarianceRAM.width_eq,Plan.H,Plan.precision,widthBudget]
  omega

theorem addr_le (a : Plan d r c) (C : Cache (15*d+r)) (pc : ℕ) :
    addressBits (max (a.window C).hi (pc+231)) ≤
      addrBudget (15*d+r) a.J a.F.size pc.size := by
  let l := 15*d+r
  let R := a.F.size + pc.size + l*l + 4*l + a.J + 16
  have small : (a.window C).hi.size ≤ R+1 := by
    have le : c ≤ l := a.hk
    have mul := Nat.mul_le_mul_right l le
    have eq : (a.window C).hi = a.F+(c*l+4*c+a.J+16) := by
      change a.next+a.J+16 = _
      rw [a.next_eq]
      simp only [Nat.add_assoc,l]
    rw [eq]
    exact ScalarBounds.size_add (by unfold R; omega) ((Setup.size_self _).trans (by unfold R; omega))
  have here : (pc+231).size ≤ R+1 := by
    have h : Nat.size 231 ≤ 8 := by decide
    exact ScalarBounds.size_add (by unfold R; omega) (h.trans (by unfold R; omega))
  change Nat.size (max _ _) ≤ _
  rcases le_total (a.window C).hi (pc+231) with h | h
  · rw [max_eq_right h]
    exact here
  · rw [max_eq_left h]
    exact small

theorem fee_le (a : Plan d r c) (C : Cache (15*d+r)) (pc : ℕ) : fee a C pc ≤ a.cost C pc := by
  rw [Plan.cost,ScalarBounds.bits_eq_size,ScalarBounds.bits_eq_size,timeBudget,fee]
  apply Nat.mul_le_mul _ (ticks_le a C)
  rw [MatVec.price_eq]
  have hi := addr_le a C pc
  have w := width_le a C
  unfold priceBudget
  dsimp only
  exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) 2)

theorem Execution.polynomial {P : Program} {z y : State} {k : ℕ}
    (e : Execution a C P z y k) :
    k ≤ stepBudget (15*d+r) a.J a.rawBits (cacheBits C) ∧
    y.time ≤ z.time + a.cost C z.pc ∧ FlagImage.Local P z y (a.cost C z.pc) := by
  have bound := e.paid.count.trans (ticks_le a C)
  have time := e.paid.cost.trans (Nat.add_le_add_left (fee_le a C _) _)
  refine ⟨bound,time,⟨k,bound.trans ?_,e.paid.returned⟩,time,e.paid.live⟩
  apply Nat.le_mul_of_pos_left
  unfold priceBudget
  dsimp only
  omega

theorem Output.bounds (o : Output a C s) :
    (a.fields C).peak c ≤ 4*a.H C+1 ∧
    (∀ i, ScalarBounds.ratBits ((a.fields C).q i) ≤ 4*a.H C+1) ∧
    0 < a.stride C ∧ a.stride C ≤
      774840978*(a.nOrig^3+3)^2 * (4*a.H C+1+4*a.nOrig^3+42) ∧
    bits (s 158) ≤ widthBudget (15*d+r) a.nOrig a.J a.rawBits (cacheBits C) := by
  obtain ⟨each,peak,stride,_⟩ := o.scan.sizes
  refine ⟨peak,fun i => (each i).trans peak,?_,?_,?_⟩
  · exact Nat.mul_pos (ScalarBounds.attempts_pos _) (by omega)
  · unfold Plan.stride ScalarBounds.tapeBound ScalarBounds.attempts Plan.precision
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right peak _) _)
  · have eq : s 158 = s 254 := o.stride.trans o.scan.stride.symm
    rw [eq]
    exact stride.trans ((a.layout C).wide.trans (width_le a C))

#print axioms stepBudget
#print axioms priceBudget
#print axioms timeBudget
#print axioms Plan.cost
#print axioms Execution.polynomial

end CVPRelease.ChartPack
