import ExactCVP.ReleaseTrialTableRun

/-! # Exact metering at the live ports, including either empty scan -/
namespace CVPRelease.TrialTable
open LinftySVP.Algorithm (Memory Program State run)
open CVP.Parameters (Schedule Cost Fits HasRate cold)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open LinkRate (const_rate scale_rate mul_zero_rate)
open GridSwitch (next)
open TurnTable (count ticks inputBits timeBudget)
open InputBounds (W)

variable {m n X : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {c : Schedule} {P : Program} {s z : State} {ρ δ : ℝ}

/-- The exact tick expression and time bound use the six entry words. -/
theorem Execution.meter (e : Execution B c us X P s z) :
    let a := (s.mem 132).toNat
    let b := (s.mem 115).toNat
    let N := (s.mem 125).toNat
    let f := (s.mem 212).toNat
    let w := inputBits (s.mem 131).toNat a (s.mem 119).toNat b N f
    let d := a+1+a*b*N
    N = 128 * 2 ^ CVP.Parameters.labels c n ∧
    z.mem 150 = s.mem 212 ∧ z.mem 151 = (d:ℤ) ∧ z.mem 212 = ((f+3*d:ℕ):ℤ) ∧
    run P (24+15*a+20*(a*b*N)) s = PMF.pure z ∧
    z.time ≤ s.time + timeBudget d w s.pc.size ∧ (z.mem 212).toNat.size ≤ w+8 := by
  dsimp only
  have a := e.arrays.args
  rw [a.coldBase,a.cold,a.hotBase,a.hot,a.copies,e.free,e.image.out.next]
  simp only [Int.toNat_natCast]
  rw [← TurnTable.ticks_eq]
  refine ⟨GridArgs.pair_count c n,e.image.out.base,e.image.out.length,rfl,
    e.placed.law,e.placed.time,?_⟩
  exact (Nat.size_le_size (Nat.le_add_left ..)).trans (TurnTable.window_bits ..)

/-- If no pair survives, the size of the boost still affects operand
widths, but never appears as a numerical multiplier of the path length. -/
def emptyPrice (c : Schedule) (pc : ℕ) : Cost := fun n L =>
  timeBudget (W L+1) (width c n L) pc.size

theorem empty_rate (fit : Fits c ρ δ) (pc : ℕ) : HasRate (emptyPrice c pc) 0 := by
  have d := ((width_rate fit).add (const_rate pc.size)).add (const_rate 10)
  have q := d.add (const_rate 3)
  have unit := ((const_rate 1).add (scale_rate 3 d)).add (mul_zero_rate q q)
  exact mul_zero_rate unit
    (scale_rate 20 ((InputBounds.W_rate.add (const_rate 1)).add (const_rate 1)))

theorem Execution.no_pairs (e : Execution (replay A x n).basis c us X P s z)
    (full : LinearIndependent ℚ A.col) (entry : Positions.Ready c A t x us s)
    (empty : (s.mem 132).toNat = 0 ∨ (s.mem 115).toNat = 0) :
    let a := (s.mem 132).toNat
    run P (24+15*a) s = PMF.pure z ∧ z.mem 151 = ((a+1:ℕ):ℤ) ∧
    z.time ≤ s.time + emptyPrice c s.pc n (cvpBits A t).length ∧
    FlagImage.Local P s z (emptyPrice c s.pc n (cvpBits A t).length) := by
  intro a
  let B := (replay A x n).basis
  have zero : a*(s.mem 115).toNat = 0 := Nat.mul_eq_zero.mpr empty
  obtain ⟨_,_,len,_,path,_,_⟩ := e.meter
  change z.mem 151 = ((a+1+a*(s.mem 115).toNat*(s.mem 125).toNat:ℕ):ℤ) at len
  change run P (24+15*a+20*(a*(s.mem 115).toNat*(s.mem 125).toNat)) s = PMF.pure z at path
  rw [zero,Nat.zero_mul,Nat.add_zero] at len
  rw [zero,Nat.zero_mul,Nat.mul_zero,Nat.add_zero] at path
  have cap := entry.bound
  rw [e.free,Int.toNat_natCast] at cap
  have w := bits_le B cap
  have orig := InputBounds.input full t
  have cols := (orig.beforeTables (orig.state x n)).grid.filtered (cold c n)
  have num : a = (coldPairs B c).length := by
    unfold a; rw [e.arrays.args.cold,Int.toNat_natCast]
  have small : total B c ≤ W (cvpBits A t).length + 1 := by
    have eq : total B c = a+1 := Int.natCast_inj.mp (e.image.out.length.symm.trans len)
    rw [eq,num,(lengths B c).1]
    exact Nat.add_le_add_right cols _
  have fee : charge B c X s.pc ≤ emptyPrice c s.pc n (cvpBits A t).length := by
    simp only [charge,emptyPrice,timeBudget]
    gcongr
  have bill := e.placed.time.trans (Nat.add_le_add_left fee _)
  have member : z ∈ (run P (24+15*a) s).support := by rw [path]; simp
  have steps := Nat.le_of_add_le_add_left ((PublicCopy.live_ticks member e.placed.live).trans bill)
  exact ⟨path,len,bill,⟨_,steps,path⟩,bill,e.placed.live⟩

#print axioms Execution.meter
#print axioms emptyPrice
#print axioms empty_rate
#print axioms Execution.no_pairs
end CVPRelease.TrialTable
