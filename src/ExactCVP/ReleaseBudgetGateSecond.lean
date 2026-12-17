import ExactCVP.ReleaseBudgetGateFirst

/-! The optional read, quotient comparison, and sequential runs. -/

namespace CVPRelease.BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)

variable {w : Window} {d : Request} {m u : Memory} {B p t : ℕ}

/-- Required only after a positive first decision. In particular a failed
first test does not need a valid pointer, let alone a bound on its target. -/
structure Measured (w : Window) (B : ℕ) (m : Memory) (p t : ℕ) : Prop extends CountAt m p t where
  high : 256 < p
  low : p < w.hi
  width : t < 2^B

theorem Measured.frame (h : Measured w B m p t) (fr : SameOutside writes m u) :
    Measured w B u p t :=
  ⟨h.toCountAt.frame h.high fr, h.high, h.low, h.width⟩

/-- Both bits, the signed balance and all six original words. -/
structure Request.Result (d : Request) (t : ℕ) (m : Memory) : Prop extends d.Ready m where
  accepted : m 211 = ((d.answer t).toNat : ℤ)

theorem quota_run (r : Room w d.n B) (i : d.Ready m) (pass : d.pass = true)
    (count : Measured w B m p t) (pow : m 22 = (d.price : ℤ)) :
    Runs w (block quotaOps) m 3 secondWrites (fun u => u 27 = (t : ℤ) - d.quota) := by
  have hi := r.bank
  have bal : m 212 = ((d.cap - d.total : ℕ) : ℤ) := by
    rw [Nat.cast_sub (d.pass_iff.mp pass), i.balance]
  have qeq : m 212 / m 22 = (d.quota : ℤ) := by
    rw [bal, pow, Request.quota, Int.natCast_ediv]
  have wb : bits (m 212) ≤ (w.env 0).width := by
    rw [bal]
    exact (r.cap d).mono (Nat.sub_le ..)
  have wp : bits (m 22) ≤ (w.env 0).width := pow ▸ r.price d
  have wq : bits (m 212 / m 22) ≤ (w.env 0).width := qeq ▸ r.quota d
  have wa : addressBits p ≤ (w.env 0).width := address_word count.low.le
  have wt : bits (m p) ≤ (w.env 0).width := count.word ▸ r.data count.width
  have ne : p ≠ 28 := by have := count.high; omega
  apply Runs.block
  · simp [quotaOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, wb, wp, wq, wa, wt, count.ptr,
      ne, count.low]
    omega
  · simp [quotaOps, writesIn, Named.Op.lower, Op.writeAddress, secondWrites, scratch]
  · simp [quotaOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      count.ptr, ne, count.word, qeq]

theorem checkTiles_run (r : Room w d.n B) (fit : d.Fits B) (i : d.Ready m)
    (pass : d.pass = true) (count : Measured w B m p t) :
    Runs w checkTiles m (5*d.n+18) secondWrites
      (fun u => u 211 = ((d.answer t).toNat : ℤ)) := by
  rw [Request.answer_of_pass pass]
  have sub : scratch ⊆ secondWrites := Finset.subset_union_left
  apply pad (k := 8+(d.tileExp*5+3+(3+4))) _ (by have := d.tileExp_le; omega)
  apply (enlarge (tile_init_run r fit i.toAtInput) sub).seq_same
  intro a fa init
  apply (enlarge (power_run r d.tileExp_le init) sub).seq_same
  intro b fb pow
  have fr := fa.trans fb
  have cb := count.frame (fr.mono Finset.subset_union_right)
  apply (quota_run r (i.frame fr) pass cb pow).seq_same
  intro x _ diff
  exact nonpos_run r[211] r.bank (Finset.mem_union_left _ scratch_ctl)
    (by simp [secondWrites]) diff ((r.data count.width).diff (r.quota d))

/-- This branch needs only a zero flag. The old contents of register 206
and every address above 256 are entirely unconstrained. -/
theorem skipTiles_run (room : 256 < w.hi) (off : m 210 = 0) :
    Runs w secondGate m 4 secondWrites (fun u => u 211 = 0) := by
  apply takeFalse (r := r[210]) (k := 1) (by change ¬0 < m 210; omega) room
    (Finset.mem_union_left _ scratch_ctl)
  · change bits (m 210) ≤ _
    rw [off]
    exact Nat.zero_le _
  · apply putBit room (by simp) (show bits (0:ℤ) ≤ 1 from Nat.zero_le _)
    simp [show ctl = 256 from rfl, Finsupp.update_apply]

def secondTicks (n : ℕ) := 5*n+19

/-- The two-step API permits the caller to change every temporary and to
supply the pointer and count after inspecting the first bit. -/
theorem second_run (r : Room w d.n B) (fit : d.Fits B) (i : d.Ready m)
    (count : d.pass = true → Measured w B m p t) :
    Runs w secondGate m (secondTicks d.n) secondWrites (d.Result t) := by
  suffices h : Runs w secondGate m (secondTicks d.n) secondWrites
      (fun u => u 211 = ((d.answer t).toNat : ℤ)) from
    h.result (fun _ fr hu => ⟨i.frame fr, hu⟩)
  cases pass : d.pass with
  | false =>
    have off : m 210 = 0 := by simp [i.bit, pass]
    rw [Request.answer_of_fail pass]
    exact pad (skipTiles_run r.bank off) (by unfold secondTicks; omega)
  | true =>
    have on : m 210 = 1 := by simp [i.bit, pass]
    have wide : bits (m 210) ≤ (w.env 0).width := by
      rw [on]
      exact r.small (x := 1) (by decide)
    exact pad (takeTrue (r := r[210]) (by change 0 < m 210; omega) r.bank wide
      (checkTiles_run r fit i pass (count pass))) (by unfold secondTicks; omega)

def ticks (n : ℕ) := firstTicks n + secondTicks n

theorem ticks_eq (n : ℕ) : ticks n = 10*n+36 := by
  unfold ticks firstTicks secondTicks
  omega

/-- Combined execution. The returned bits, frame, and prefix refer to
the same number of instructions of the same placed caller program. -/
theorem gate_run (r : Room w d.n B) (fit : d.Fits B) (i : d.AtInput m)
    (count : d.pass = true → Measured w B m p t) :
    Runs w gate m (ticks d.n) writes (d.Result t) := by
  apply (first_run r fit i).seq
  intro u fr ready
  exact second_run r fit ready (fun h => (count h).frame (fr.mono Finset.subset_union_left))

#print axioms second_run
#print axioms gate_run

end CVPRelease.BudgetGate
