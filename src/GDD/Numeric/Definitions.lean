module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Rate functions and limiting parameters from GDD -/

@[expose] public section

noncomputable section

namespace GDD.Numeric

/-- Gaussian radial rate. -/
def J (z : ℝ) : ℝ := (z - 1 - Real.log z) / (2 * Real.log 2)

/-- Spherical cap rate. -/
def P (u : ℝ) : ℝ := -Real.logb 2 (1 - u ^ 2) / 2

/-- Shell volume rate. -/
def W (a : ℝ) : ℝ := Real.logb 2 (2 * Real.exp 1 * a) / 2

/-- Wedge rate at common threshold `u` and correlation `t`. -/
def K (u t : ℝ) : ℝ := -Real.logb 2 (1 - 2 * u ^ 2 / (1 + t)) / 2

def x (κ : ℝ) : ℝ := (2 : ℝ) ^ (2 * κ - 2)

def K0 (κ : ℝ) : ℝ := -Real.logb 2 (1 - x κ) / 2

def alpha0 (κ : ℝ) : ℝ := Real.logb 2 (1 + x κ) / 2

def u0 (κ : ℝ) : ℝ := Real.sqrt (x κ / (1 + x κ))

def bStar (κ : ℝ) : ℝ := (1 + x κ) / (2 * Real.exp 1)

def c (κ : ℝ) : ℝ := 2 * x κ / Real.exp 1

def ufStar (κ : ℝ) : ℝ := (1 - x κ) / (1 + x κ)

def q0 (κ : ℝ) : ℝ := 2 * (1 - u0 κ)

def z0Star (κ : ℝ) : ℝ := 1 / (1 + u0 κ)

/-- Shell energy at height `j` in a tree with terminal energy `b` and depth `D`. -/
def shellEnergy (b q : ℝ) (D j : ℕ) : ℝ := b * q ^ ((j : ℤ) - (D : ℤ))

/-- Bridge energy at an internal height `1 ≤ j ≤ D`. -/
def bridgeEnergy (b q : ℝ) (D j : ℕ) : ℝ :=
  4 * shellEnergy b q D (j - 1) - shellEnergy b q D j

/-- Limiting source energy at a specified depth. -/
def a0 (κ : ℝ) (D : ℕ) : ℝ := bStar κ / q0 κ ^ D

/-- The last internal bridge energy. -/
def eMin (κ : ℝ) : ℝ := bStar κ * (4 / q0 κ - 1)

/-- Limiting terminal bridge energy. -/
def eFinal (κ : ℝ) : ℝ := 4 * bStar κ - c κ

def rawRate (κ : ℝ) : ℝ := P (u0 κ) + J (z0Star κ)

def approxRate (κ γ : ℝ) : ℝ := K0 κ + 1 / (2 * (γ ^ 2 - 1) * Real.log 2)

def klKappa : ℝ := 401 / 1000

def klDepth : ℕ := 9

/-- The limiting DGS space rate. -/
def pStar : ℝ := Real.logb 2 (4 / 3) / 2

/-- The limiting DGS time rate. -/
def kStar : ℝ := Real.logb 2 (3 / 2) / 2

/-- Limiting rate of terminal proposals in the full-batch construction. -/
def batchQ : ℝ := 2 * pStar - P (3 / 5)

/-- Terminal reverse overlap rate in the full-batch construction. -/
def batchRT : ℝ := Real.logb 2 (5 / 4) / 2

/-- Wedge rate of the reverse terminal search in the full-batch construction. -/
def batchKR : ℝ := K (1 / 3) (1 / Real.sqrt 5)

/-- Limiting supply exponent of an inner bin in the full-batch construction. -/
def batchSupply (z : ℝ) : ℝ := batchQ - max 0 (-Real.logb 2 (135 * z / 64) / 2) + J z

end GDD.Numeric
