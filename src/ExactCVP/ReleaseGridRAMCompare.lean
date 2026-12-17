import ExactCVP.ReleaseGridRAMModel

/-! # Signed magnitudes and running maxima on physical registers -/

namespace CVPRelease.GridRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {s : Memory}

/-- The loop guard doubles as a one-shot conditional when the body clears it.
The bound includes the failed test and both compiler transfers. -/
theorem once {body : Text} {k : ℕ} {E : Finset ℕ} {post : Memory → Prop}
    (room : 256 < W.hi) (ctrl : ctl ∈ E) (wide : bits (s 23) ≤ (W.env 0).width)
    (yes : 0 < s 23 → Runs W body s k E (fun u => u 23 = 0 ∧ post (u.update ctl 1)))
    (no : ¬0 < s 23 → post (s.update ctl 1)) :
    Runs W (.whilePos r[23] body) s (k+6) E post := by
  by_cases on : 0 < s 23
  · obtain ⟨u, j, path, hj, ⟨zero, out⟩, fr, pre⟩ := yes on
    have val : (u.update ctl 1) 23 = 0 := by
      simp [Finsupp.update_apply, show ctl = 256 from rfl, zero]
    have off : ¬0 < (u.update ctl 1) 23 := by rw [val]; omega
    have fit : bits ((u.update ctl 1) 23) ≤ (W.env 0).width := by rw [val]; exact Nat.zero_le _
    refine ⟨_, 1+j+2+3, Steps.whileMore on room wide path (Steps.whileDone off room fit),
      by omega, ?_, (fr.update ctrl 1).update ctrl 1,
      prefixIn_whileMore on ctrl path pre (prefixIn_whileDone off ctrl)⟩
    simpa using out
  · exact ⟨_, 3, Steps.whileDone on room wide, by omega, no on,
      (SameOutside.refl E s).update ctrl 1, prefixIn_whileDone on ctrl⟩

def absOps : Ops :=
  [.const r[22] 0, .sub r[23] r[22] r[20]]

def flipOps : Ops :=
  [.add r[20] r[23] r[22], .const r[23] 0]

def absText : Text := .seq (block absOps) (.whilePos r[23] (block flipOps))

def measure : Text := .seq absText Setup.sizeText

def smallWrites : Finset ℕ := {20,21,22,23,256}

theorem abs_run {z : ℤ} (room : 256 < W.hi) (fit : bits z ≤ (W.env 0).width)
    (h : s 20 = z) :
    Runs W absText s 10 smallWrites (fun u => u 20 = (z.natAbs : ℤ)) := by
  have start : Runs W (block absOps) s 2 smallWrites
      (fun u => u 20 = z ∧ u 22 = 0 ∧ u 23 = -z) := by
    refine Runs.block absOps ?_ ?_ ?_
    · simp [absOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
        memoryAddresses, Finsupp.update_apply, h, fit, show bits (0:ℤ) = 0 from rfl]
      omega
    · simp [absOps, writesIn, Named.Op.lower, writeAddress, smallWrites]
    · simp [absOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h]
  refine start.seq_same (j := 2+6) ?_
  rintro u _ ⟨val, zero, neg⟩
  have bound : bits (u 23) ≤ (W.env 0).width := by rw [neg, Setup.neg_bits]; exact fit
  apply once room (by decide) bound
  · intro pos
    have eq : (z.natAbs : ℤ) = -z := by omega
    refine Runs.block flipOps ?_ ?_ ?_
    · simp [flipOps, safeBlock, safeOp, Named.Op.lower, instruction, operands,
        memoryAddresses, zero, bound, show bits (0:ℤ) = 0 from rfl]
      omega
    · simp [flipOps, writesIn, Named.Op.lower, writeAddress, smallWrites]
    · simp [flipOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, zero, neg, eq,
        show ctl = 256 from rfl]
  · intro off
    simp only [Finsupp.update_apply, show ctl = 256 from rfl, val]
    split <;> omega

theorem measure_run {z : ℤ} {g : ℕ} (room : 256 < W.hi) (fit : g + 2 ≤ (W.env 0).width)
    (hz : bits z ≤ g) (h : s 20 = z) :
    Runs W measure s (7*g+14) smallWrites (fun u => u 21 = (bits z : ℤ)) := by
  have wide : z.natAbs.size ≤ (W.env 0).width := hz.trans (by omega)
  have path := (abs_run room wide h).seq fun _ _ val =>
    Setup.size_run room (by omega) wide val
  exact path.mono (by decide) (by change z.natAbs.size ≤ g at hz; omega) (fun _ _ v => v)

def compareOps : Ops := [.sub r[23] r[21] r[24]]
def raiseOps : Ops := [.add r[24] r[24] r[23], .const r[23] 0]

/-- Replace 24 with the greater of 24 and 21, using signed subtraction. -/
def maxText : Text := .seq (block compareOps) (.whilePos r[23] (block raiseOps))

def maxWrites : Finset ℕ := {23,24,256}

theorem max_run {a b g : ℕ} (room : 256 < W.hi) (fit : g + 1 ≤ (W.env 0).width)
    (ha : a.size ≤ g) (hb : b.size ≤ g) (va : s 24 = (a : ℤ)) (vb : s 21 = (b : ℤ)) :
    Runs W maxText s 9 maxWrites (fun u => u 24 = ((max a b : ℕ) : ℤ)) := by
  have wa : bits (a : ℤ) ≤ (W.env 0).width := ha.trans (by omega)
  have wb : bits (b : ℤ) ≤ (W.env 0).width := hb.trans (by omega)
  have start : Runs W (block compareOps) s 1 maxWrites
      (fun u => u 24 = (a : ℤ) ∧ u 23 = (b : ℤ) - a) := by
    refine Runs.block compareOps ?_ ?_ ?_
    · simp [compareOps, safeBlock, safeOp, Named.Op.lower, instruction, operands,
        memoryAddresses, va, vb, addressBits, FasterSVP.RAM.bitsN]
      omega
    · simp [compareOps, writesIn, Named.Op.lower, writeAddress, maxWrites]
    · simp [compareOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, va, vb]
  refine start.seq_same (j := 2+6) ?_
  rintro u _ ⟨acc, diff⟩
  have wd : bits (u 23) ≤ (W.env 0).width := by
    rw [diff]
    exact (LinftySVP.Random.bits_sub_le (b:ℤ) (a:ℤ) hb ha).trans fit
  apply once room (by decide) wd
  · intro pos
    have wa' : bits (u 24) ≤ (W.env 0).width := acc ▸ wa
    refine Runs.block raiseOps ?_ ?_ ?_
    · simp [raiseOps, safeBlock, safeOp, Named.Op.lower, instruction, operands,
        memoryAddresses, wa', wd, show bits (0:ℤ) = 0 from rfl]
      omega
    · simp [raiseOps, writesIn, Named.Op.lower, writeAddress, maxWrites]
    · simp [raiseOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, acc, diff,
        show ctl = 256 from rfl, max_eq_right (by omega : a ≤ b)]
  · intro off
    simp [Finsupp.update_apply, show ctl = 256 from rfl, acc, max_eq_left (by omega : b ≤ a)]

end CVPRelease.GridRAM
