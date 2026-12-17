import ExactCVP.ReleaseScalarLoopText

/-! # Register transitions for the scalar loop -/

namespace CVPRelease.ScalarLoop

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open ScalarBounds (ratBits attempts)
open RSA.Machine.Primitives
open ExpLoop (Exact)

/-- The pending state has no accepted value. After a hit the live guard
is cleared, even if the unused suffix is nonempty. -/
structure Registers (c : ℚ) (used left : ℕ) (out : Option ℤ) (m : Memory) : Prop where
  status : m 242 = if out.isSome then 1 else 0
  scalar : m 244 = out.getD (ScalarBounds.nearest c)
  guard : m 245 = if out.isSome then 0 else (left : ℤ)
  counter : m 246 = (used : ℤ)

variable {W : Window} {m n : Memory} {q c : ℚ} {p w d l : ℕ} {a : Option ℤ}

theorem Registers.frame (r : Registers c d l a m)
    (keep : ∀ i, i = 242 ∨ (244 ≤ i ∧ i ≤ 246) → n i = m i) : Registers c d l a n :=
  ⟨(keep 242 (by decide)).trans r.status, (keep 244 (by decide)).trans r.scalar,
   (keep 245 (by decide)).trans r.guard, (keep 246 (by decide)).trans r.counter⟩

theorem Registers.control (r : Registers c d l a m) : Registers c d l a (m.update ctl 1) :=
  r.frame fun i hi => by simp [Finsupp.update_apply,
    show i ≠ ctl by change i ≠ 256; omega]

theorem init_exact (room : 256 < W.hi) (hdr : Header m q c p)
    (mode : bits (m 230) ≤ (W.env 0).width) (cap : bits (m 235) ≤ (W.env 0).width) :
    Exact W (block initOps) m 4 auxWrites (Registers c 0 (attempts p) none) := by
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  apply Exact.of_block initOps
  · simp [initOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, mode, cap, zero]
    omega
  · simp [initOps, writesIn, Named.Op.lower, Op.writeAddress, auxWrites]
  · constructor <;> simp [initOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, hdr.mode, hdr.attempts]

/-- The attempt code is allowed to overwrite status. These three registers
survive both the reader and the attempt code. -/
structure Pending (c : ℚ) (used left : ℕ) (m : Memory) : Prop where
  scalar : m 244 = ScalarBounds.nearest c
  guard : m 245 = (left : ℤ)
  counter : m 246 = (used : ℤ)

theorem count_exact (room : 256 < W.hi) (r : Pending c d (l+1) m)
    (gd : bits (m 245) ≤ (W.env 0).width) (ct : bits (m 246) ≤ (W.env 0).width) :
    Exact W (block countOps) m 3 {245, 246, 247} (Pending c (d+1) l) := by
  have one : bits (1 : ℤ) ≤ (W.env 0).width := AtanLoop.literal_word room (n := 1) (by decide)
  apply Exact.of_block countOps
  · simp [countOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, gd, ct, one]
    omega
  · simp [countOps, writesIn, Named.Op.lower, Op.writeAddress]
  · constructor <;> simp [countOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, r.scalar, r.guard, r.counter]

theorem save_exact {k : ℤ} (room : 256 < W.hi) (ok : m 242 = 1) (value : m 243 = k)
    (ct : m 246 = (d : ℤ)) (fit : bits (m 243) ≤ (W.env 0).width) :
    Exact W (block saveOps) m 2 auxWrites (Registers c d l (some k)) := by
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  apply Exact.of_block saveOps
  · simp [saveOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, zero, fit]
    omega
  · simp [saveOps, writesIn, Named.Op.lower, Op.writeAddress, auxWrites]
  · constructor <;> simp [saveOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, ok, value, ct]

/-- On rejection 243 can contain an arbitrarily large stale integer.
Only the positive branch needs its width. -/
theorem select_exact (room : 256 < W.hi) (r : Pending c d l m) (ans : Answer m a)
    (fit : ∀ k, a = some k → bits k ≤ (W.env 0).width) :
    Exact W selectText m 3 auxWrites (Registers c d l a) := by
  cases a with
  | none =>
    change m 242 = 0 at ans
    have off : ¬ 0 < m 242 := by omega
    have wd : bits (m 242) ≤ (W.env 0).width := by rw [ans]; exact Nat.zero_le _
    have tr := (Build.Trace.skip W auxWrites m).ifNonpos (r := r[242]) (a := block saveOps)
      off room wd (by decide)
    have reg : Registers c d l none m := ⟨ans, r.scalar, r.guard, r.counter⟩
    exact ⟨_, tr.steps, reg.control, tr.frame, tr.writes⟩
  | some k =>
    change m 242 = 1 ∧ m 243 = k at ans
    have on : 0 < m 242 := by omega
    have wd : bits (m 242) ≤ (W.env 0).width := by
      rw [ans.1]
      exact AtanLoop.literal_word room (n := 1) (by decide)
    obtain ⟨u, path, res, fr, wr⟩ := save_exact (c := c) (l := l) room ans.1 ans.2 r.counter
      (by rw [ans.2]; exact fit k rfl)
    have tr := (show Build.Trace W auxWrites (block saveOps) m u 2 from ⟨path, fr, wr⟩).ifPos
      (r := r[242]) (b := .skip) on room wd
    exact ⟨_, tr.steps, res, tr.frame, tr.writes⟩

theorem finish_exact (room : 256 < W.hi) (r : Pending c d (l+1) m) (ans : Answer m a)
    (gd : bits (m 245) ≤ (W.env 0).width) (ct : bits (m 246) ≤ (W.env 0).width)
    (fit : ∀ k, a = some k → bits k ≤ (W.env 0).width) :
    Exact W (.seq (block countOps) selectText) m (3+3) auxWrites (Registers c (d+1) l a) := by
  apply (count_exact room r gd ct).seq (by decide) (Finset.Subset.refl _)
  intro u fr next
  apply select_exact room next _ fit
  cases a with
  | none => exact (fr 242 (by decide)).trans ans
  | some k =>
    change m 242 = 1 ∧ m 243 = k at ans
    exact ⟨(fr 242 (by decide)).trans ans.1, (fr 243 (by decide)).trans ans.2⟩

end CVPRelease.ScalarLoop
