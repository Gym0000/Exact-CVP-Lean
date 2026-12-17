import ExactCVP.ReleaseVarianceRAMPlaced

/-! # Polynomial tick, data, bit-time and sparse-space bounds -/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)


/-- Space addresses and the code position enter the estimate only via their bit lengths. -/
def baseBits (a : Bases) (pc : ℕ) :=
  max (max (ScalarBounds.bits a.d) (ScalarBounds.bits a.e))
    (max (max (ScalarBounds.bits a.delta) (ScalarBounds.bits a.qs)) (ScalarBounds.bits pc))

def addressBudget (A n : ℕ) := A + 2*n + 8
def wordBudget (A n H p : ℕ) := width n H p + addressBudget A n + 2
def timeBudget (A n H p : ℕ) :=
  ReverseRAM.charge (addressBudget A n) (width n H p) (ticks n H)
def spaceBudget (A n H p : ℕ) :=
  extraSpace n (addressBudget A n) (wordBudget A n H p)

theorem polynomial (A n H p : ℕ) :
    let d := 4*H + 6*p + n + 91
    let a := A + 2*n + 8
    let t := 18 + n*(104*H+97)
    ticks n H = t ∧ wordBudget A n H p = d+a+2 ∧
      timeBudget A n H p = (1+3*a+(d+a+3)^2)*t ∧
      spaceBudget A n H p = (186+2*n)*(a+(2*(d+a+2)+1)+1) := by
  unfold timeBudget wordBudget spaceBudget
  rw [wordBudget, ticks_eq, width_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩

variable {n k H p A fuel : ℕ} {a : Bases} {x : Data k} {s z : State} {P : Program}

theorem ticks_le (hk : k ≤ n) (H : ℕ) : ticks k H ≤ ticks n H := by
  rw [ticks_eq, ticks_eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _

theorem address_le (hk : k ≤ n) (a : Bases) (pc H p : ℕ) :
    addressBits (max (window a k H p).hi (pc+110)) ≤ addressBudget (baseBits a pc) n := by
  let B := baseBits a pc + 2*n + 7
  have bases : a.d.size ≤ B ∧ a.e.size ≤ B ∧ a.delta.size ≤ B ∧ a.qs.size ≤ B ∧ pc.size ≤ B := by
    simp only [B, baseBits, ScalarBounds.bits_eq_size]
    omega
  have count : k.size ≤ B := (Setup.size_self _).trans (by unfold B; omega)
  have pairs : (2*k).size ≤ B := (Setup.size_self _).trans (by unfold B; omega)
  have len : Nat.size 110 ≤ B := (show Nat.size 110 ≤ 7 by decide).trans (by unfold B; omega)
  have lift {i j : ℕ} (hi : i.size ≤ B+1) (hj : j.size ≤ B+1) : (max i j).size ≤ B+1 := by
    rcases le_total i j with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  obtain ⟨d, e, s, q, c⟩ := bases
  exact lift (lift (lift (ScalarBounds.size_add d count) (ScalarBounds.size_add e count))
    (lift (ScalarBounds.size_add s count) (ScalarBounds.size_add q pairs)))
    (ScalarBounds.size_add c len)

theorem word_le (hk : k ≤ n) (a : Bases) (pc H p : ℕ) :
    ((window a k H p).env 110).width ≤ wordBudget (baseBits a pc) n H p := by
  have addr := (Nat.size_le_size (max_le_max_left (window a k H p).hi
    (Nat.le_add_left 110 pc))).trans (address_le hk a pc H p)
  have mono : width k H p ≤ width n H p := by unfold width; omega
  exact Nat.add_le_add_right (Nat.add_le_add mono addr) _

theorem Execution.budget
    (e : Execution (window a k H p) (s.pc+110) P s z x a H p fuel) (hk : k ≤ n) :
    let A := baseBits a s.pc
    fuel ≤ ticks n H ∧ z.time ≤ s.time + timeBudget A n H p ∧
      z.peak ≤ max s.peak (space s.mem + spaceBudget A n H p) := by
  have addr := address_le hk a s.pc H p
  have localAddr : addressBits (window a k H p).hi ≤ addressBudget (baseBits a s.pc) n :=
    (Nat.size_le_size (le_max_left _ _)).trans addr
  have mono : width k H p ≤ width n H p := by unfold width; omega
  have word := word_le hk a s.pc H p
  have cost := ReverseRAM.charge_mono (B := width k H p) addr (ticks_le hk H)
  have charge : ReverseRAM.charge (addressBits (max (window a k H p).hi (s.pc+110)))
      (width k H p) (ticks k H) ≤ timeBudget (baseBits a s.pc) n H p := by
    apply cost.trans
    unfold timeBudget ReverseRAM.charge
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) _) _)
  refine ⟨e.count.trans (ticks_le hk H), e.time.trans (Nat.add_le_add_left charge _),
    e.peak.trans (max_le_max_left _ (Nat.add_le_add_left ?_ _))⟩
  unfold spaceBudget extraSpace
  exact Nat.mul_le_mul (by omega) (by omega)

#print axioms baseBits
#print axioms addressBudget
#print axioms wordBudget
#print axioms timeBudget
#print axioms spaceBudget
#print axioms polynomial
#print axioms Execution.budget

end CVPRelease.VarianceRAM
