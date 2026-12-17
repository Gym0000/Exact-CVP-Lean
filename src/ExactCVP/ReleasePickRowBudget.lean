import ExactCVP.ReleasePickRowArrays

/-! Instruction and bit-cost bounds, including all indirect addresses and relocated jumps. -/

namespace CVPRelease.PickRow

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open CenterBits
open ScalarBounds (tapeBound)
open IntegerReverse (tapeBits)
variable {d r D k H Y : ℕ} {a : Bases} {W : Window} {m u : Memory} {x : Leaf d r D k}

/-- L is the bit length of the row count. -/
def prefixSteps (n p L : ℕ) :=
  let c := 2*L+p+3
  57 + 14*c + (p+2)*(9*c+16) + 13*L + 8*n

def joinedSteps (n p L H Y : ℕ) := prefixSteps n p L + ReverseRAM.ticks n n H Y p

theorem Leaf.log_size (x : Leaf d r D k) : x.xs.length.size = Nat.log 2 x.xs.length + 1 := by
  rw [← Scalar.bitLength_eq, Scalar.bitLength, ite_eq_right x.pos.ne']

theorem cost_le (hv : 0 < x.V) :
    x.cost ≤ prefixSteps (15*d+r) x.p x.xs.length.size := by
  have h := (x.size_bounds hv).2
  have mul := Nat.mul_le_mul_left (x.p+2) (Nat.add_le_add_right (Nat.mul_le_mul_left 9 h) 16)
  have sz := x.log_size
  rw [Leaf.cost, budget_eq]
  unfold prefixSteps
  dsimp only
  omega

def baseBits (a : Bases) (pc : ℕ) :=
  ScalarBounds.bits a.sums + ScalarBounds.bits a.table + ScalarBounds.bits a.src +
    ScalarBounds.bits a.vec + ScalarBounds.bits a.rows + ScalarBounds.bits a.qs + ScalarBounds.bits pc

def addressBudget (A n p w L : ℕ) := A + 3*n + 2*L + 6*p + w + 82

theorem size_max {j l B : ℕ} (hj : j.size ≤ B) (hl : l.size ≤ B) : (max j l).size ≤ B := by
  rcases le_total j l with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem attempts_size (p : ℕ) : (ScalarBounds.attempts p).size ≤ 2*p+33 := by
  cases p with
  | zero => decide
  | succ p => exact (ScalarBounds.attempts_size (Nat.succ_pos p)).trans (by omega)

/-- A linear address-width bound even for a huge resident child list. -/
theorem address_le (hv : 0 < x.V) (a : Bases) (pc data : ℕ) {size : ℕ} (code : size ≤ 486) :
    addressBits (max (x.window a data).hi (pc+size)) ≤
      addressBudget (baseBits a pc) (15*d+r) x.p x.w x.xs.length.size := by
  let n := 15*d+r
  let B := baseBits a pc + 3*n + 2*x.xs.length.size + 6*x.p + x.w + 80
  have hk : k ≤ n := x.hk
  have ptr : a.sums.size ≤ B+1 ∧ a.table.size ≤ B+1 ∧ a.src.size ≤ B+1 ∧
      a.vec.size ≤ B+1 ∧ a.rows.size ≤ B+1 ∧ a.qs.size ≤ B+1 ∧ pc.size ≤ B+1 := by
    simp only [B, baseBits, ScalarBounds.bits_eq_size]
    omega
  have first : x.batch.first.size ≤ B := by
    rw [x.first_eq]
    have cap := (Setup.size_self _).trans (x.size_bounds hv).2
    exact (ScalarBounds.size_mul (Setup.size_self (x.p+2)) cap).trans (by unfold B; omega)
  have last : x.last.size ≤ B := by
    have stride := ScalarBounds.size_mul (attempts_size x.p) (Setup.size_self (x.w+4*x.p+42))
    exact (ScalarBounds.size_mul (Setup.size_self k) stride).trans (by unfold B; omega)
  have len : x.length.size ≤ B+1 := ScalarBounds.size_add first last
  have array : x.xs.length.size ≤ B+1 := by unfold B; omega
  have records : (x.xs.length*(n-k)).size ≤ B+1 :=
    (ScalarBounds.size_mul (le_refl x.xs.length.size) (Setup.size_self _)).trans (by unfold B; omega)
  have dim : n.size ≤ B+1 := (Setup.size_self n).trans (by unfold B; omega)
  have rows : (k*(2+2*n)).size ≤ B+1 :=
    (ScalarBounds.size_mul (Setup.size_self k) (Setup.size_self _)).trans (by unfold B; omega)
  have pairs : (2*k).size ≤ B+1 := (Setup.size_self _).trans (by unfold B; omega)
  have words : size.size ≤ B+1 :=
    (Nat.size_le_size code).trans ((show Nat.size 486 ≤ 9 by decide).trans (by unfold B; omega))
  obtain ⟨s,t,c,v,rh,q,p⟩ := ptr
  exact size_max (size_max (size_max (ScalarBounds.size_add s array) (ScalarBounds.size_add t records))
    (size_max (ScalarBounds.size_add c len) (size_max (ScalarBounds.size_add v dim)
      (size_max (ScalarBounds.size_add rh rows) (ScalarBounds.size_add q pairs)))))
    (ScalarBounds.size_add p words)

def Leaf.price (x : Leaf d r D k) (a : Bases) (pc data fuel : ℕ) :=
  ReverseRAM.charge (addressBudget (baseBits a pc) (15*d+r) x.p x.w (ScalarBounds.bits x.xs.length)) data fuel

theorem price_le (hv : 0 < x.V) (a : Bases) (pc data : ℕ) {size fuel cap : ℕ}
    (hc : size ≤ 486) (hf : fuel ≤ cap) :
    (x.window a data).unit (pc+size) * fuel ≤ x.price a pc data cap := by
  rw [Leaf.price, ScalarBounds.bits_eq_size]
  exact ReverseRAM.charge_mono (address_le hv a pc data hc) hf

def Leaf.prefixTime (x : Leaf d r D k) (a : Bases) (pc Y : ℕ) :=
  x.price a pc (prefixWidth x.xs.length x.p Y) (prefixSteps (15*d+r) x.p (ScalarBounds.bits x.xs.length))

def Leaf.joinedTime (x : Leaf d r D k) (a : Bases) (pc H Y : ℕ) :=
  x.price a pc (joinedWidth (15*d+r) x.xs.length x.p H Y)
    (joinedSteps (15*d+r) x.p (ScalarBounds.bits x.xs.length) H Y)

end CVPRelease.PickRow
