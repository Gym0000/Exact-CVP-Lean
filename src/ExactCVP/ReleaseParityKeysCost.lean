import ExactCVP.ReleaseParityKeysPlaced

/-!
# Explicit log-cost bounds

The only placement parameters used in the price are address bit lengths.
For the adjacent layout the three sparse intervals fit an address budget
linear in n, the length of u in bits, and the caller's placement widths.
-/

namespace CVPRelease.ParityKeys

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open Edge (RowAt TableAt Fits FitsTable ExactRun Log loopLog loopLog_length Observed)
open ScoreRAM (Traced)
open WinnerRAM (Bases)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

open LinftySVP.Algorithm renaming space → ramSpace

variable {W : Window} {B : Bases} {n p u w L k d : ℕ}
  {xs : List (Spec.Coeff n)} {score : Fin xs.length → ℤ}
  {P : Prog} {s z : CPU}

def priceFor (w d : ℕ) := 1 + 3*d + (w+d+3)*(w+d+3)

def timeBound (u n w d : ℕ) := (u+1)*((10*n+83)*priceFor w d)

def spaceBound (u w d : ℕ) := (u+1)*(23*(d+2*(w+d+2)+2))

theorem price_eq (W : Window) (L : ℕ) :
    W.unit L = priceFor W.width (max W.hi L).size := by
  rw [Window.unit, price, pow_two]
  rfl

theorem price_mono {a b : ℕ} (h : a ≤ b) : priceFor w a ≤ priceFor w b :=
  Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add_left h _) _)
      (Nat.add_le_add_right (Nat.add_le_add_left h _) _))

theorem time_le (width : (max W.hi L).size ≤ d) :
    W.unit L * ticks u n ≤ timeBound u n W.width d := by
  rw [price_eq, Nat.mul_comm, timeBound, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (ticks_le ..) (price_mono width)

theorem space_le (width : (max W.hi L).size ≤ d) :
    extraSpace W L u ≤ spaceBound u W.width d := by
  have addr : W.hi.size ≤ d := (Nat.size_le_size (le_max_left ..)).trans width
  change (23+5*u) * (W.hi.size + 2*(W.width + (max W.hi L).size + 2) + 2) ≤ _
  rw [spaceBound, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem Placed.time_le (r : Placed W p B xs score L P s z k) (width : (max W.hi L).size ≤ d) :
    z.time ≤ s.time + timeBound xs.length n W.width d :=
  r.path.charge.trans (Nat.add_le_add_left (ParityKeys.time_le width) _)

theorem Placed.space_le (r : Placed W p B xs score L P s z k) (width : (max W.hi L).size ≤ d) :
    z.peak ≤ max s.peak (ramSpace s.mem + spaceBound xs.length W.width d) :=
  r.peak.trans (max_le_max_left _ (Nat.add_le_add_left (ParityKeys.space_le width) _))

private theorem add_size (a b : ℕ) : (a+b).size ≤ max a.size b.size + 1 := by
  have h := bits_add_bound (a : ℤ) (b : ℤ) (L := max a.size b.size)
    (le_max_left ..) (le_max_right ..)
  rw [← Int.natCast_add] at h
  exact h

private theorem mul_size (a b : ℕ) : (a*b).size ≤ a.size + b.size := by
  have h := bits_mul_bound (a : ℤ) (b : ℤ)
  rw [← Int.natCast_mul] at h
  exact h

/-- In particular the cost does not contain a factor of the dictionary capacity. -/
theorem endpoint_bits (p u n : ℕ) : (endpoint p u n).size ≤ p.size + u.size + n + 6 := by
  have h₁ := mul_size u n
  have h₂ := mul_size 3 u
  have h₃ := mul_size 3 (2^n)
  rw [Nat.size_pow] at h₃
  have three : (3 : ℕ).size = 2 := rfl
  have hn : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have a := add_size p (u*n)
  have b := add_size (p+u*n) (3*u)
  have c := add_size (p+u*n+3*u) (3*2^n)
  unfold endpoint
  omega

def window (p u n w : ℕ) := WinnerRAM.window (endpoint p u n) w

def addressBudget (p u n L : ℕ) := p.size + u.size + n + L.size + 6

theorem window_bits (p u n w L : ℕ) :
    (max (window p u n w).hi L).size ≤ addressBudget p u n L := by
  change (max (endpoint p u n) L).size ≤ _
  unfold addressBudget
  have := endpoint_bits p u n
  rcases max_choice (endpoint p u n) L with eq | eq <;> rw [eq] <;> omega

/-- Explicit sparse placement and a single caller-selected code address.
No bound on the magnitude of entry scratch or on earlier peak usage occurs. -/
theorem adjacent_placed (high : 256 < p) (h : Input p (adjacent p xs.length n) xs score s.mem)
    (hx : FitsTable w xs.get) (hs : Fits w score) (live : s.halted = false)
    (code : AtPC P s.pc (program s.pc)) :
    let d := addressBudget p xs.length n (s.pc+109)
    ∃ z k, Placed (window p xs.length n w) p (adjacent p xs.length n) xs score
        (s.pc+109) P s z k ∧
      z.time ≤ s.time + timeBound xs.length n w d ∧
      z.peak ≤ max s.peak (ramSpace s.mem + spaceBound xs.length w d) := by
  have lay : Layout (window p xs.length n w) p (adjacent p xs.length n) xs.length n :=
    adjacent_layout high le_rfl
  obtain ⟨z, k, r⟩ := placed lay h hx hs live code le_rfl
  exact ⟨z, k, r, r.time_le (window_bits ..), r.space_le (window_bits ..)⟩

#print axioms priceFor
#print axioms timeBound
#print axioms spaceBound
#print axioms price_mono
#print axioms Placed.time_le
#print axioms Placed.space_le
#print axioms add_size
#print axioms mul_size
#print axioms price_eq
#print axioms time_le
#print axioms space_le
#print axioms endpoint_bits
#print axioms window_bits
#print axioms adjacent_placed

end CVPRelease.ParityKeys
