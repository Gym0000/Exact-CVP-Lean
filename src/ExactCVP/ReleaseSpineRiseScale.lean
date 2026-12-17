import ExactCVP.ReleaseSpineRiseFetch

/-! # Computing a positive unreduced target from the three earlier words -/

namespace CVPRelease.SpineRise

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open PickScan (Fraction power)
open Spine (Frame plan)
open SpineRAM (top record actual Stored)
open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstr,
  writeAddress → opWrite

open LinftySVP.Random (bits_mul_le)

variable {n b i d lo hi : ℕ} {u v : Memory} {p : Fraction} {W : Window}

def lengthBound (n : ℕ) := ScalarBounds.bits n+2
def depthBound (n : ℕ) := 24 * Nat.pow (lengthBound n) 4
def width (n b : ℕ) :=
  2*b + 2*n + 24*lengthBound n + Nat.pow (lengthBound n) 3 + depthBound n + 32

def window (d n b : ℕ) : Window := ⟨258, max 257 (top d (n+1)), width n b, by decide⟩

structure Room (W : Window) (n b : ℕ) : Prop where
  reg : 256 < W.hi
  wide : width n b ≤ (W.env 0).width

theorem room (d n b : ℕ) : Room (window d n b) n b :=
  ⟨lt_of_lt_of_le (by decide : 256 < 257) (le_max_left ..),
    by simp only [window,Window.env]; omega⟩

structure Fits (b : ℕ) (p : Fraction) : Prop where
  num : bits p.num ≤ b
  den : bits p.den ≤ b

theorem log_le (n : ℕ) : (2*n-1).size ≤ lengthBound n := by
  simpa only [lengthBound, ScalarBounds.bits_eq_size, CVP.Parameters.ell, ScalarBounds.clog_two_eq_size] using PickScan.ell_bits n

theorem index_le (idx : i ≤ Pick.count n) : i ≤ (lengthBound n)^3 := by
  rw [Pick.count_eq] at idx
  rw [lengthBound, ScalarBounds.bits_eq_size]
  exact idx.trans (Nat.pow_le_pow_left (PickScan.ell_bits n) 3)

theorem depth_le (idx : i ≤ Pick.count n) : depth n i ≤ depthBound n := by
  unfold depth depthBound Regime.logarithm
  rw [ScalarBounds.bits_eq_size]
  calc
    _ ≤ 24 * lengthBound n * (lengthBound n)^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (log_le n)) (index_le idx)
    _ = _ := by rw [Nat.pow_eq]; ring

theorem target_bits (fit : Fits b p) (idx : i ≤ Pick.count n) :
    Fits (2*b+depthBound n+1) (target p n i) := by
  have h := fit.num
  have g := fit.den
  have prod := bits_mul_le p.num p.den
  have sq := bits_mul_le p.den p.den
  have last := bits_mul_le (p.num*p.den) (power n i)
  have wd : bits (power n i : ℤ) = depth n i + 1 := by
    rw [power_eq, Setup.bits_nat, Nat.size_pow]
  have := depth_le idx
  constructor <;> simp only [target] <;> omega

namespace Room

theorem small (h : Room W n b) {k : ℕ} (hk : k ≤ width n b) :
    bits (k : ℤ) ≤ (W.env 0).width := (Setup.size_self k).trans (hk.trans h.wide)

theorem pair (h : Room W n b) (fit : Fits b p) :
    bits p.num ≤ (W.env 0).width ∧ bits p.den ≤ (W.env 0).width := by
  have e := h.wide
  have := fit.num
  have := fit.den
  unfold width at e
  omega

theorem index (h : Room W n b) (idx : i ≤ Pick.count n) :
    bits (i : ℤ) ≤ (W.env 0).width :=
  h.small (by have := index_le idx; simp only [width, Nat.pow_eq]; omega)

theorem rank (h : Room W n b) {k : ℕ} (le : k ≤ n+1) : bits (k : ℤ) ≤ (W.env 0).width :=
  h.small (by unfold width; omega)

theorem pow (h : Room W n b) (idx : i ≤ Pick.count n) : depth n i+1 ≤ (W.env 0).width :=
  le_trans (by have := depth_le idx; unfold width; omega) h.wide

end Room

theorem sizeSeed (h : Room W n b) (pos : 0 < n)
    (rank : u 205 = (n : ℤ)) (one : u 23 = 1) :
    Exec W lo hi Setup.loopWrites (block sizeOps) u 2
      (fun v => v 20 = ((2*n-1 : ℕ) : ℤ)) := by
  have reg := h.reg
  have wn : addressBits n ≤ (W.env 0).width := h.rank (Nat.le_succ n)
  have w1 := WarmTargets.one_width W
  have wt : bits ((n : ℤ)+n) ≤ (W.env 0).width := by
    simpa only [Nat.cast_add] using h.small (k := n+n) (by unfold width; omega)
  refine Exec.block sizeOps ?_ ?_ rfl rfl ?_
  · simp [sizeOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, rank, one, wn, w1, wt]
    omega
  · simp [sizeOps, writesIn, Named.Op.lower, opWrite, Setup.loopWrites]
  · simp [sizeOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, rank, one,
      two_mul, Nat.cast_sub (show 1 ≤ n+n by omega)]

theorem depthSeed (h : Room W n b) (idx : i ≤ Pick.count n)
    (lg : u 21 = ((2*n-1).size : ℤ)) (index : u 179 = (i : ℤ)) :
    Exec W lo hi Setup.loopWrites (block depthOps) u 3
      (fun v => v 20 = (depth n i : ℤ)) := by
  have reg := h.reg
  have ll := log_le n
  have wi : addressBits i ≤ (W.env 0).width := h.index idx
  have wl : addressBits (2*n-1).size ≤ (W.env 0).width :=
    h.small (k := (2*n-1).size) (by unfold width; omega)
  have wc : bits 24 ≤ (W.env 0).width := h.small (k := 24) (by unfold width; omega)
  have wm : bits (24*((2*n-1).size : ℤ)) ≤ (W.env 0).width := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      h.small (k := 24*(2*n-1).size) (by unfold width; omega)
  refine Exec.block depthOps ?_ ?_ rfl rfl ?_
  · simp [depthOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, lg, index, wi, wl, wc, wm]
    omega
  · simp [depthOps, writesIn, Named.Op.lower, opWrite, Setup.loopWrites]
  · simp [depthOps, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply, lg, index, depth, Regime.logarithm, ScalarBounds.bits_eq_size]

def scaleWrites : Finset ℕ := Setup.loopWrites ∪ {177,178,179}

def Scaled (p : Fraction) (n i : ℕ) (v : Memory) : Prop :=
  v 177 = (target p n i).num ∧ v 178 = (target p n i).den ∧ v 179 = 1

theorem scaleFinish (h : Room W n b) (fit : Fits b p) (idx : i ≤ Pick.count n)
    (num : u 177 = p.num) (den : u 178 = p.den) (pow : u 21 = (power n i : ℤ)) :
    Exec W lo hi scaleWrites (block scaleOps) u 4 (Scaled p n i) := by
  have reg := h.reg
  obtain ⟨wn,wd⟩ := h.pair fit
  have wp : addressBits (power n i) ≤ (W.env 0).width := by
    rw [power_eq]; change (2^depth n i : ℕ).size ≤ _
    rw [Nat.size_pow]; exact h.pow idx
  have wm : bits (p.num*p.den) ≤ (W.env 0).width :=
    (bits_mul_le _ _).trans ((Nat.add_le_add fit.num fit.den).trans
      (le_trans (by unfold width; omega) h.wide))
  have w1 := WarmTargets.one_width W
  refine Exec.block scaleOps ?_ ?_ rfl rfl ?_
  · simp [scaleOps, safeBlock, safeOp, Named.Op.lower, opInstr, opEval, operands,
      memoryAddresses, Finsupp.update_apply, num, den, pow, wn, wd, wp, wm, w1]
    omega
  · simp [scaleOps, writesIn, Named.Op.lower, opWrite, scaleWrites]
  · simp [scaleOps, Scaled, target, evalBlock, Named.Op.lower, opEval, Finsupp.update_apply,
      num, den, pow]

theorem scale_path (h : Room W n b) (pos : 0 < n) (fit : Fits b p) (idx : i ≤ Pick.count n)
    (rank : u 205 = (n : ℤ)) (one : u 23 = 1)
    (num : u 177 = p.num) (den : u 178 = p.den) (index : u 179 = (i : ℤ)) :
    Exec W lo hi scaleWrites scale u (scaleTicks n i) (Scaled p n i) := by
  rw [scaleTicks, Regime.logarithm, ScalarBounds.bits_eq_size]
  have sub : Setup.loopWrites ⊆ scaleWrites := Finset.subset_union_left
  apply (sizeSeed h pos rank one).follow sub
  intro a fa seed
  have wide : (2*n-1).size ≤ (W.env 0).width :=
    (log_le n).trans (le_trans (by unfold width; omega) h.wide)
  apply (sizePath h.reg wide seed).follow sub
  intro x fx lg
  have ix := ((fa.trans fx) 179 (by decide)).trans index
  apply (depthSeed h idx lg ix).follow sub
  intro y fy exp
  apply (powPath h.reg (h.pow idx) exp).follow sub
  intro z fz pw
  have fr := ((fa.trans fx).trans fy).trans fz
  rw [← power_eq] at pw
  exact scaleFinish h fit idx ((fr 177 (by decide)).trans num) ((fr 178 (by decide)).trans den) pw

#print axioms depthBound
#print axioms width
#print axioms window
#print axioms target_bits
#print axioms scale_path

end CVPRelease.SpineRise
