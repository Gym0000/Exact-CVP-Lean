import ExactCVP.ReleaseTabSelectResident

/-! Prices for the physical caller, including the code end, operands,
indirect addresses and all prefix states. -/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

/-- Per-row polynomial. The last argument is the binary length of the raw
count, including zero for the empty input. -/
def residentRate (p n b : ℕ) :=
  (23 + 7*b) + (17*((p+1)*(n+1)) + (16*n + 5*b + 32))

/-- Width expressed in the rank, the data width, the lengths of p, n and
u, and the maximum address length. -/
def wordBound (n w bp bn bu a : ℕ) :=
  (w+1)*n + w + bu + 3*(2*(2*w + bn + 1) + bp + 4*w) + bn + 10 + a + 2

def tickPrice (n w bp bn bu a : ℕ) :=
  1 + 3*a + Nat.pow (wordBound n w bp bn bu a + 1) 2

def bitCost (p n u w a perRow : ℕ) :=
  tickPrice n w (digits p) (digits n) (digits u) a * ((u+1)*perRow)

theorem resident_ticks_le (p n : ℕ) {u k : ℕ} (hk : k ≤ u) :
    residentTicks p n u k ≤ (u+1) * residentRate p n u.size := by
  have first : prepareTicks u + 7 ≤ (u+1)*(23+7*u.size) := by
    rw [Nat.add_mul, one_mul]
    rw [prepareTicks, digits_eq]
    omega
  have second : ScoreRAM.tableTicks k p n ≤ (u+1)*(17*((p+1)*(n+1))) := by
    apply (ScoreRAM.table_rate k p n).2.trans
    calc
      _ = (k+1)*(17*((p+1)*(n+1))) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right hk 1)
  have third : filterBudget u k n ≤ (u+1)*(16*n+5*u.size+32) := by
    rw [filterBudget, digits_eq]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hk 1)
  rw [residentRate, Nat.mul_add (u+1), Nat.mul_add (u+1) (17*_)]
  unfold residentTicks
  omega

theorem window_width (H L p n u w : ℕ) :
    ((window H p n u w).env L).width =
      wordBound n w p.size n.size u.size (addressBits (max H L)) := by
  simp only [window, Window.env, width, digits_eq, wordBound]

theorem window_price (H L p n u w : ℕ) :
    (window H p n u w).unit L =
      tickPrice n w p.size n.size u.size (addressBits (max H L)) := by
  rw [Window.unit, window_width]
  rfl

theorem cost_eq (H L p n u w perRow : ℕ) :
    bitCost p n u w (addressBits (max H L)) perRow =
      (window H p n u w).unit L * ((u+1)*perRow) := by
  simp only [bitCost, digits_eq, window_price]

/-- Every instantiated placement has the actual run equation, span, write
prefix, PrefixIn, and SameOutside at every reachable prefix via Placed.
The time field pays for the actual number of instructions. -/
structure Charged (H L p n u w perRow : ℕ) (code : Text) (P : Program)
    (a z : State) (ticks cap : ℕ) (E : Finset ℕ) : Prop extends
    DistinctRows.Placed (window H p n u w) L code P a z ticks cap E where
  steps : ticks ≤ (u+1)*perRow
  words : PrefixBounds P a ticks H (wordBound n w p.size n.size u.size (addressBits (max H L)))
  cost : z.time ≤ a.time + bitCost p n u w (addressBits (max H L)) perRow

variable {H L p n u w perRow cap : ℕ} {P : Program} {a : State}

theorem charge {code : Text} {E : Finset ℕ} {post : Memory → Prop}
    (h : Runs (window H p n u w) code a.mem cap E post)
    (budget : cap ≤ (u+1)*perRow) (live : a.halted = false)
    (atPC : At P a.pc (fragment ctl (lowered code) a.pc))
    (limit : a.pc + (lowered code).size ≤ L) :
    ∃ z k, Charged H L p n u w perRow code P a z k cap E ∧ post z.mem := by
  obtain ⟨z, k, path, done⟩ := DistinctRows.place_run h live atPC limit
  have steps := path.bound.trans budget
  refine ⟨z, k, ⟨path, steps, ?_, ?_⟩, done⟩
  · rw [← window_width]
    exact path.span.prefix
  · rw [cost_eq]
    exact path.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ steps) _)

variable {B : Buffers} {c : Scalars} {X : IntTable p n} {y : Fin p → ℤ}
  {A : Basis p n} {t : Fin p → ℚ} {qSq : ℚ} {xs : List (Coeff n)}

/-- No supplied width or PC origin is needed for the charged resident call. -/
theorem resident_placed
    (l : Layout (window H p n xs.length (dataWidth c X y xs)) B p n xs.length)
    (h : Resident B c X y xs a.mem) (rep : Represents c X y A t qSq)
    (live : a.halted = false) (atPC : At P a.pc (residentProgram a.pc)) (limit : a.pc+156 ≤ L) :
    ∃ z k, Charged H L p n xs.length (dataWidth c X y xs) (residentRate p n xs.length.size)
      residentText P a z k (residentTicks p n xs.length (distinct xs).length)
      (residentWrites B (distinct xs).length n (answer c A t qSq xs).length) ∧
      z.pc = a.pc+156 ∧ Result B c X y A t qSq xs z.mem := by
  obtain ⟨z, k, path, done⟩ := charge (resident_run l h (bounds_data ..) le_rfl rep)
    (resident_ticks_le p n (distinct_le xs)) live atPC limit
  exact ⟨z, k, path, path.pc, done⟩

#print axioms wordBound
#print axioms tickPrice
#print axioms residentRate
#print axioms resident_ticks_le
#print axioms charge
#print axioms resident_placed

end CVPRelease.TabSelect
