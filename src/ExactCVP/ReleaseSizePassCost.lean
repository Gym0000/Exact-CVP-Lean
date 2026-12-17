import ExactCVP.ReleaseSizePassLoop

/-! # Price and width polynomials for the entire pass

D and Q denote bit lengths of the output address and entry PC. The layout
implies both n and n² are at most d. Thus three times d covers even the
scratch row. Only the 91-instruction fragment contributes to the PC bound.
-/

namespace CVPRelease.SizePass

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table correction change)
open Edge (ExactRun Observed Log TableAt RowAt FitsTable loopLog)
open ScoreRAM (Traced)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, State → MachineState,
  Program → Code, run → execute

variable {W : Window} {s y : Mem} {n w a d k : ℕ} {C : Table n}

def window (d n w : ℕ) : Window := BackRAM.window (d+n*n+n) n w n

theorem layout (hi : 258 ≤ a) (gap : a+n*n ≤ d) : Layout (window d n w) a d n :=
  ⟨hi, gap, le_rfl⟩

theorem wide (d n w : ℕ) : BackRAM.width n w n ≤ ((window d n w).env 0).width :=
  BackRAM.window_fits ..

def addressPoly (D Q : ℕ) := D + Q + 7

def wordPoly (n w D Q : ℕ) := 2*((n+1)*(w+n+6)) + n + n + addressPoly D Q + 2

def unitPoly (n w D Q : ℕ) := 1 + 3*addressPoly D Q + (wordPoly n w D Q + 1)^2

def tickPoly (n : ℕ) := 5*n^3 + 30*n^2 + 7*n + 12

def pricePoly (n w D Q : ℕ) := unitPoly n w D Q * tickPoly n

theorem tickPoly_mono : Monotone tickPoly := by
  intro x y h
  unfold tickPoly
  gcongr

variable {n' w' D D' Q Q' pc : ℕ}

theorem wordPoly_mono (hn : n ≤ n') (hw : w ≤ w') (hd : D ≤ D') (hq : Q ≤ Q') :
    wordPoly n w D Q ≤ wordPoly n' w' D' Q' := by
  unfold wordPoly addressPoly
  gcongr

theorem unitPoly_mono (hn : n ≤ n') (hw : w ≤ w') (hd : D ≤ D') (hq : Q ≤ Q') :
    unitPoly n w D Q ≤ unitPoly n' w' D' Q' := by
  unfold unitPoly addressPoly
  have wh := wordPoly_mono hn hw hd hq
  gcongr

theorem pricePoly_mono (hn : n ≤ n') (hw : w ≤ w') (hd : D ≤ D') (hq : Q ≤ Q') :
    pricePoly n w D Q ≤ pricePoly n' w' D' Q' :=
  Nat.mul_le_mul (unitPoly_mono hn hw hd hq) (tickPoly_mono hn)

theorem address_le (gap : a+n*n ≤ d) (pc : ℕ) :
    (max (d+n*n+n) (pc+91)).size ≤ addressPoly d.size pc.size := by
  have nd := Nat.le_mul_self n
  have dh : d < 2^d.size := Nat.size_le.mp le_rfl
  have ph : pc < 2^pc.size := Nat.size_le.mp le_rfl
  have dest : (d+n*n+n).size ≤ d.size+2 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    omega
  have code : (pc+91).size ≤ pc.size+7 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    omega
  unfold addressPoly
  rcases le_total (d+n*n+n) (pc+91) with h | h
  · rw [max_eq_right h]
    omega
  · rw [max_eq_left h]
    omega

theorem words_le (gap : a+n*n ≤ d) (w pc : ℕ) :
    ((window d n w).env (pc+91)).width ≤ wordPoly n w d.size pc.size := by
  have ns : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [window, BackRAM.window_width]
  unfold BackRAM.wordBound wordPoly
  have addr := address_le gap pc
  omega

theorem unit_le (gap : a+n*n ≤ d) (w pc : ℕ) :
    (window d n w).unit (pc+91) ≤ unitPoly n w d.size pc.size := by
  have addr := address_le gap pc
  have words := words_le gap w pc
  change 1 + 3*(max (d+n*n+n) (pc+91)).size + (((window d n w).env (pc+91)).width+1)^2 ≤ _
  unfold unitPoly
  gcongr

theorem price_le (gap : a+n*n ≤ d) (w pc : ℕ) :
    (window d n w).unit (pc+91) * passTicks n ≤ pricePoly n w d.size pc.size := by
  exact Nat.mul_le_mul (unit_le gap w pc) (ticks_eq n).le

/-- The same polynomial majorizes both the clock and the instruction count. -/
theorem ticks_le_price (n w D Q : ℕ) : passTicks n ≤ pricePoly n w D Q := by
  rw [ticks_eq]
  exact Nat.le_mul_of_pos_left _ (show 0 < unitPoly n w D Q by unfold unitPoly; omega)

#print axioms tickPoly_mono
#print axioms wordPoly_mono
#print axioms pricePoly_mono
#print axioms price_le

end CVPRelease.SizePass
