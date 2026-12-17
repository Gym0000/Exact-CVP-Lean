import ExactCVP.ReleaseRouteTapePlaced

/-! # Concrete address and bit charges

Only the path width enters the data component of the window. The stride,
the largest one-past-end pointer and physical code targets contribute
through their binary lengths. Initial scratch contents do not enter the
price. There is no high workspace beyond the two output arrays.
-/

namespace CVPRelease.RouteTape

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open TapeRAM (Resident Reads readsIn sources Accesses)
open Front (Bits cut number readDigit readRecord readList recordBits recordBits_eq)
open LinftySVP.Algorithm.Structured.Op renaming instruction → opInstr, eval → opEval,
  writeAddress → opWrite
open LinftySVP.Algorithm renaming bits → wordBits, addressBits → addrBits, Memory → Mem
open LinftySVP.Algorithm renaming Program → Prog, State → St, Instr → Ins, run → execute,
  instructionCost → charge

variable {q d e B p k u n : ℕ}

/-- Include the intermediate stride even when multiplication by u gives zero. -/
def ceiling (q d e B p k u : ℕ) :=
  let L := recordBits B p k
  max (max L (q+L*u)) (max (d+u) (e+u))

def listWindow (q d e B p k u : ℕ) : Window :=
  ⟨258, ceiling q d e B p k u, (k+1)*(p+1), by decide⟩

def recordWindow (q B p k : ℕ) : Window :=
  ⟨258, q+recordBits B p k, (k+1)*(p+1), by decide⟩

theorem list_room : Room (listWindow q d e B p k u) q d e B p k u := by
  constructor <;> simp only [listWindow, ceiling, Window.env] <;> omega

theorem record_wide : (k+1)*(p+1) ≤ ((recordWindow q B p k).env 0).width := by
  simp only [recordWindow, Window.env]; omega

/-- Price for one instruction when the address budget is A bits. -/
def unitPrice (p k A : ℕ) := 1 + 3*A + Nat.pow ((k+1)*(p+1) + A + 3) 2

def recordCost (q B p k n : ℕ) :=
  unitPrice p k (RouteKey.bitLength (max (q+recordBits B p k) n)) * recordTicks p k

def listCost (q d e B p k u n : ℕ) :=
  unitPrice p k (RouteKey.bitLength (max (ceiling q d e B p k u) n)) * listTicks p k u

theorem record_cost_eq :
    (recordWindow q B p k).unit n * recordTicks p k = recordCost q B p k n := by
  rw [recordCost, RouteKey.bitLength_eq]
  rfl

theorem list_cost_eq :
    (listWindow q d e B p k u).unit n * listTicks p k u = listCost q d e B p k u n := by
  rw [listCost, RouteKey.bitLength_eq]
  rfl

/-- A logarithmic bound in the separate bases, record stride, tape
length, output length, and the entire caller's image length. -/
def addressBudget (q d e L u n : ℕ) :=
  let source := max (RouteKey.bitLength q) (RouteKey.bitLength (L*u))
  let bases := max (RouteKey.bitLength d) (RouteKey.bitLength e)
  let dest := max bases (RouteKey.bitLength u)
  max (max source dest + 1) (max (RouteKey.bitLength L) (RouteKey.bitLength n))

theorem sum_bits (a b : ℕ) : addrBits (a+b) ≤ max (addrBits a) (addrBits b) + 1 := by
  let A := max (addrBits a) (addrBits b)
  have ha : a < 2^A := Nat.size_le.mp (le_max_left (addrBits a) (addrBits b))
  have hb : b < 2^A := Nat.size_le.mp (le_max_right (addrBits a) (addrBits b))
  apply Nat.size_le.mpr
  change a+b < 2^(A+1)
  rw [pow_succ]
  omega

theorem max_bits (a b : ℕ) : addrBits (max a b) = max (addrBits a) (addrBits b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (show addrBits a ≤ addrBits b from Nat.size_le_size h)]
  · rw [max_eq_left h, max_eq_left (show addrBits b ≤ addrBits a from Nat.size_le_size h)]

theorem address_bound :
    addrBits (max (ceiling q d e B p k u) n) ≤ addressBudget q d e (recordBits B p k) u n := by
  have tape := sum_bits q (recordBits B p k*u)
  have paths := sum_bits d u
  have marks := sum_bits e u
  simp only [ceiling, max_bits, addressBudget, RouteKey.bitLength_eq]
  omega

theorem list_cost_le :
    listCost q d e B p k u n ≤ unitPrice p k (addressBudget q d e (recordBits B p k) u n) *
      (28*(u+1)*(p+1)*(k+1)) := by
  rw [listCost, RouteKey.bitLength_eq]
  apply Nat.mul_le_mul _ (list_rate p k u).2
  exact TapeRAM.unitPrice_mono address_bound

theorem record_cost_le :
    recordCost q B p k n ≤ unitPrice p k (addrBits (max (q+recordBits B p k) n)) *
      (20*(p+1)*(k+1)) := by
  rw [recordCost, RouteKey.bitLength_eq]
  exact Nat.mul_le_mul_left _ (record_rate p k).2

#print axioms listTicks
#print axioms ceiling
#print axioms unitPrice
#print axioms recordCost
#print axioms listCost
#print axioms addressBudget
#print axioms list_cost_le
#print axioms record_cost_le

end CVPRelease.RouteTape
