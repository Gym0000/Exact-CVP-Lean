import ExactCVP.ReleaseWindowStepTrace

/-! # Polynomial charges from unprocessed field and address sizes -/

namespace CVPRelease.WindowStep

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Random (bits_mul_le)
open CVPBase
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized diagonals predecessors denominator)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction Represents Arrays pivots power fourth scaled)
open ExpLoop (Exact)

variable {m n h a i H : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window}

open ScalarBounds (size_add size_mul bits_eq_size)

/-- No arithmetic result enters this maximum. Only the input fraction,
the scale, the diagonal, and the predecessor words contribute. -/
def inputBits (C : Cache n) (p : Fraction) :=
  max (AdjCheck.cacheBits C) (max (bits C.denominator) (max (bits p.num) (bits p.den)))

def dataBudget (F B : ℕ) := width (7*F + (B+2) + 24*Nat.pow (B+2) 4 + 1)

def stepBudget (n h : ℕ) := 39 + PickLoop.stepBound (n-h) (ScalarBounds.bits n)

def addrBudget (a n L : ℕ) := 2*a.size + 5*n.size + L.size + 32

def operandBudget (a n L F : ℕ) :=
  dataBudget F (ScalarBounds.bits n) + addrBudget a n L + 2

def wordBudget (a n L F : ℕ) := 2*operandBudget a n L F + 1

def fee (a n h L F : ℕ) :=
  ReverseRAM.charge (addrBudget a n L) (dataBudget F (ScalarBounds.bits n)) (stepBudget n h)

theorem input_le (hF : inputBits C p ≤ H) (h : ℕ) :
    PickScan.fieldBits (pivots C h) (argument p C.denominator) ≤ 4*H := by
  simp only [inputBits, max_le_iff] at hF
  obtain ⟨cacheFit, sc, pn, pd⟩ := hF
  apply PickScan.fields_le.mpr
  constructor
  · have := bits_mul_le p.num p.den
    have := bits_mul_le p.den p.den
    have := bits_mul_le (p.num*p.den) C.denominator
    have := bits_mul_le (p.num*p.den*C.denominator) C.denominator
    simp only [argument, scaled, positivePair]
    omega
  · intro j
    have fit := AdjCheck.cacheBits_le.mp cacheFit
    exact ⟨(fit.diagonal (Pick.offset h j)).trans (by omega),
      (fit.before (Pick.offset h j)).trans (by omega)⟩

theorem width_bound (a h : ℕ) (C : Cache n) (p : Fraction) :
    (window a h C p).width ≤ dataBudget (inputBits C p) (ScalarBounds.bits n) := by
  have fields := input_le (C := C) (p := p) le_rfl h
  let F := inputBits C p
  have raw : bits C.denominator ≤ F ∧ bits p.num ≤ F ∧ bits p.den ≤ F := by
    simp only [F, inputBits]
    omega
  change C.denominator.natAbs.size ≤ F ∧ p.num.natAbs.size ≤ F ∧ p.den.natAbs.size ≤ F at raw
  change width (allowance C h p) ≤ dataBudget F _
  unfold dataBudget width allowance PickScan.uniformBits
  simp only [bits_eq_size]
  change _ ≤ 4*F at fields
  omega

theorem steps_bound (n h : ℕ) : ticks n h ≤ stepBudget n h := by
  have := PickLoop.ticks_le (n-h) n
  unfold ticks stepBudget
  omega

theorem addr_bound (a n h L : ℕ) (hh : h ≤ n) :
    addressBits (max (ceiling a n h) L) ≤ addrBudget a n L := by
  let K := a.size + 2*n.size + 6
  have addr : (a + CacheRAM.cells n).size ≤ K :=
    (Nat.size_le_size (le_max_left (a+CacheRAM.cells n) (0+30))).trans
      (AdjCheck.address_bound a n 0)
  have nb : (descriptor a n h).nb.size ≤ K := by
    apply le_trans _ addr
    apply Nat.size_le_size
    simp only [descriptor, diagonals, CacheRAM.targets, CacheRAM.cells]
    omega
  have db : (descriptor a n h).db.size ≤ K := by
    apply le_trans _ addr
    apply Nat.size_le_size
    simp only [descriptor, predecessors, diagonals, CacheRAM.targets, CacheRAM.cells]
    omega
  have scan : addressBits (max (PickScan.cells (descriptor a n h) (n-h)) L) ≤
      addrBudget a n L := by
    apply (PickScan.addr_le ..).trans
    have count := Nat.size_le_size (Nat.sub_le n h)
    have ns : (descriptor a n h).ns.size = 1 := by change Nat.size 1 = 1; decide
    have ds : (descriptor a n h).ds.size = 1 := by change Nat.size 1 = 1; decide
    simp only [PickScan.addrBits, bits_eq_size, ns, ds, addrBudget]
    unfold K at nb db
    omega
  rw [ceiling, max_assoc]
  rcases le_total (a+CacheRAM.cells n) (max (PickScan.cells (descriptor a n h) (n-h)) L)
    with l | l
  · rwa [max_eq_right l]
  · rw [max_eq_left l]
    exact addr.trans (by unfold K addrBudget; omega)

theorem charge_bound {L : ℕ} (hh : h ≤ n) (C : Cache n) (p : Fraction) (a : ℕ) :
    let w := window a h C p
    ReverseRAM.charge (addressBits (max w.hi L)) w.width (ticks n h) ≤
      fee a n h L (inputBits C p) := by
  intro w
  have addr := addr_bound a n h L hh
  have wd := width_bound a h C p
  unfold fee ReverseRAM.charge
  apply Nat.mul_le_mul _ (steps_bound n h)
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 addr) 1)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add wd addr) 3) 2)

theorem operand_bound {L : ℕ} (hh : h ≤ n) (C : Cache n) (p : Fraction) (a : ℕ) :
    ((window a h C p).env 0).width ≤ operandBudget a n L (inputBits C p) := by
  simp only [Window.env, Nat.max_zero]
  apply Nat.add_le_add_right
  exact Nat.add_le_add (width_bound ..)
    ((Nat.size_le_size (le_max_left _ L)).trans (addr_bound a n h L hh))

#print axioms inputBits
#print axioms fee
#print axioms charge_bound
#print axioms operand_bound

end CVPRelease.WindowStep
