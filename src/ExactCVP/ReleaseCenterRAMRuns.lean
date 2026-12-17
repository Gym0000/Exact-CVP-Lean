import ExactCVP.ReleaseCenterRAMRaw
import ExactCVP.ReleaseCenterRAMTrace

/-!
# Reduction and physical return to the scalar ABI

The argument to the library normalizer is the unreduced signed pair
from the two passes. Its existing path is reused with a refined frame.
-/

namespace CVPRelease.CenterRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open CVPBase.Distance (clear)

variable {n H Y row vec i : ℕ} {a : ℚ} {f : Fin n → ℚ} {x : Fin n → ℤ}
  {W : Window} {m u : Memory}

variable {q c : ℚ} {w p : ℕ}

structure Reduced (c : ℚ) (w : ℕ) (m : Memory) : Prop where
  num : m 20 = c.num
  den : m 21 = (c.den : ℤ)
  numBits : bits (m 20) ≤ w
  denBits : bits (m 21) ≤ w

/-- Registers 222 and 223 contain the two canonical fields. -/
structure Output (c : ℚ) (w : ℕ) (m : Memory) : Prop where
  num : m 222 = c.num
  den : m 223 = (c.den : ℤ)
  numBits : bits (m 222) ≤ w
  denBits : bits (m 223) ≤ w

theorem Output.size (o : Output c w m) : ScalarBounds.ratBits c ≤ w := by
  have hn := o.numBits
  have hd := o.denBits
  rw [o.num] at hn
  rw [o.den] at hd
  exact (fits_iff.mp ⟨Nat.size_le.mp hn, Nat.size_le.mp hd⟩)

theorem Output.input (o : Output c w u) (fr : SameOutside writes m u)
    (qn : m 220 = q.num) (qd : m 221 = (q.den : ℤ)) (prec : m 224 = (p : ℤ)) :
    SamplingABI.Input u q c p :=
  ⟨(protected_cells fr 220 (by decide)).trans qn,
    (protected_cells fr 221 (by decide)).trans qd, o.num, o.den,
    (protected_cells fr 224 (by decide)).trans prec⟩

theorem normalize_run (b : Bounds W row vec a f x H Y) (r : Raw a f x m) :
    Runs W normalize m (22 + 12 * width n H Y) writes
      (Reduced ((dotNum (dotDen a f) a f x : ℚ) / dotDen a f) (width n H Y)) := by
  obtain ⟨bn, bd, _⟩ := r.bounds b
  obtain ⟨u, k, trace, hk, hn, hd, wn, wd⟩ := RSA.RAM.Lib.Scalar.normCore_run
    (m 20) (m 21) (width n H Y) rfl rfl b.room bn bd width_pos b.word
  have path : Steps W normalize m u k := trace.steps
  have tight : RSA.RAM.Lib.Scalar.Trace W writes normalize m u k :=
    ⟨path, checked_prefix normalize_checked path⟩
  rw [r.num, r.den, Int.cast_natCast] at hn hd
  exact ⟨u, k, path, hk, ⟨hn, hd, wn, wd⟩, tight.frame, tight.prefixIn⟩

theorem return_run (room : 256 < W.hi) (wide : w ≤ (W.env 0).width)
    (h : Reduced c w m) : Runs W (block returnOps) m 3 writes (Output c w) := by
  have wr : writesIn writes returnOps m := by
    simp [returnOps, writesIn, writeAddress, Named.Op.lower, mem_writes]
  refine Runs.block returnOps ?_ wr ⟨?_, ?_, ?_, ?_⟩
  · have hn := h.numBits.trans wide
    have hd := h.denBits.trans wide
    simp [returnOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply]
    omega
  all_goals simp [returnOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    h.numBits, h.denBits]
  all_goals first | exact h.num | exact h.den

/-- The exact fraction on return, including when the raw words have a common factor. -/
theorem runs_fraction (b : Bounds W row vec a f x H Y) (h : Resident m row vec a f x) :
    Runs W text m (ticks n H Y) writes
      (Output ((dotNum (dotDen a f) a f x : ℚ) / dotDen a f) (width n H Y)) := by
  have scan := (raw_run b h).mono scan_subset le_rfl (next := Raw a f x) (fun _ _ r => r)
  unfold text ticks
  exact scan.seq_same fun _ _ raw =>
    (normalize_run b raw).seq_same fun _ _ reduced => return_run b.room b.word reduced

/-- End-to-end correctness in the library judgment. -/
theorem runs (b : Bounds W row vec a f x H Y) (h : Resident m row vec a f x) :
    Runs W text m (ticks n H Y) writes
      (Output (a - ∑ j, (x j : ℚ) * f j) (width n H Y)) := by
  rw [dot_eq a f x]
  exact runs_fraction b h

/-- A scalar-ready header, with the tape base and caller words unchanged. -/
theorem prepare (b : Bounds W row vec a f x H Y) (h : Resident m row vec a f x)
    (qn : m 220 = q.num) (qd : m 221 = (q.den : ℤ)) (prec : m 224 = (p : ℤ)) :
    let z := a - ∑ j, (x j : ℚ) * f j
    Runs W text m (ticks n H Y) writes (fun u => SamplingABI.Input u q z p ∧
      u 225 = m 225 ∧ (∀ j, 240 ≤ j → j ≠ 256 → u j = m j) ∧ Resident u row vec a f x) :=
  (runs b h).result fun _ fr o => ⟨o.input fr qn qd prec, protected_cells fr 225 (by decide),
    fun j _ _ => protected_cells fr j (by omega), h.frame b fr⟩

#print axioms normalize_run
#print axioms runs_fraction
#print axioms runs
#print axioms prepare

end CVPRelease.CenterRAM

