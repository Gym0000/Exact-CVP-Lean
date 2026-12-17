import ExactCVP.ReleasePackRowsCode

/-!
# Exact setup trace

The exponent is an ordinary data word. The proof counts all of the
instructions of Setup.powText without imposing an address bound on w.
-/

namespace CVPRelease.PackRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)

variable {W : Window} {m : Memory} {src dst u d w j n : ℕ}

theorem scale_width (w : ℕ) : bits (scale w : ℤ) = w+1 := by
  rw [scale_eq, Setup.bits_nat, Nat.size_pow]

theorem radix_width (w : ℕ) : bits (radix w : ℤ) = w+2 := by
  rw [radix_eq, Setup.bits_nat, Nat.size_pow]

theorem double_exact (room : 256 < W.hi) (wide : j+(n+1)+1 ≤ (W.env 0).width)
    (x : m 20 = ((n+1 : ℕ) : ℤ)) (a : m 21 = (scale j : ℤ)) :
    ∃ v, ExactRun W (block Setup.doubleOps) m v 3 Setup.loopWrites ∧
      v 20 = (n : ℤ) ∧ v 21 = (scale (j+1) : ℤ) := by
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wx : bits ((n : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ, Setup.bits_nat]
    exact (Setup.size_self _).trans (by omega)
  have wa := scale_width j
  have safe : safeBlock W Setup.doubleOps m := by
    simp [Setup.doubleOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, x, a, one, wx, wa]
    omega
  have writes : writesIn Setup.loopWrites Setup.doubleOps m := by
    simp [Setup.doubleOps, writesIn, Named.Op.lower, Op.writeAddress, Setup.loopWrites]
  refine ⟨_, ExactRun.ofBlock Setup.doubleOps safe writes, ?_⟩
  simp [Setup.doubleOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    x, a, scale_eq, pow_succ, mul_two]

private theorem powerLoop_exact (room : 256 < W.hi) (wide : j+n+1 ≤ (W.env 0).width)
    (x : m 20 = (n : ℤ)) (a : m 21 = (scale j : ℤ)) :
    ∃ v, ExactRun W (.whilePos r[20] (block Setup.doubleOps)) m v
      (n * (3+3) + 3) Setup.loopWrites ∧ v 21 = (scale (j+n) : ℤ) := by
  have ctrl : ctl ∈ Setup.loopWrites := by decide
  have test : bits (m 20) ≤ (W.env 0).width := by
    rw [x, Setup.bits_nat]
    exact (Setup.size_self _).trans (by omega)
  induction n generalizing j m with
  | zero =>
    have off : ¬0 < m 20 := by omega
    rw [Nat.zero_mul, Nat.zero_add]
    exact ⟨_, ⟨Steps.whileDone off room test, (SameOutside.refl _ m).update ctrl 1,
      prefixIn_whileDone off ctrl⟩, by simp [Finsupp.update_apply, show ctl = 256 from rfl, a]⟩
  | succ n ih =>
    have on : 0 < m 20 := by omega
    obtain ⟨v, step, vx, va⟩ := double_exact room wide x a
    have xv : v.update ctl 1 20 = (n : ℤ) := by
      simp [Finsupp.update_apply, show ctl = 256 from rfl, vx]
    have av : v.update ctl 1 21 = (scale (j+1) : ℤ) := by
      simp [Finsupp.update_apply, show ctl = 256 from rfl, va]
    have tv : bits (v.update ctl 1 20) ≤ (W.env 0).width := by
      rw [xv, Setup.bits_nat]
      exact (Setup.size_self _).trans (by omega)
    obtain ⟨z, tail, out⟩ := ih (j := j+1) (by omega) xv av tv
    rw [show (n+1)*(3+3)+3 = 1+3+2+(n*(3+3)+3) by omega,
      show j + (n+1) = j+1+n by omega]
    exact ⟨z, ⟨Steps.whileMore on room test step.steps tail.steps,
      (step.frame.update ctrl 1).trans tail.frame,
      prefixIn_whileMore on ctrl step.steps step.writes tail.writes⟩, out⟩

theorem powerStart_exact (m : Memory) (room : 256 < W.hi) :
    ExactRun W (.atom (.const r[21] 1)) m (m.update 21 1) 1 Setup.loopWrites := by
  let op : Named.Op (Fin 256) := .const r[21] 1
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeOp W m (op.lower bank 0) := by
    simp [op, safeOp, Named.Op.lower, Op.instruction, operands, memoryAddresses, one]
    omega
  have written : (op.lower bank 0).writeAddress m ∈ Setup.loopWrites := by
    simp [op, Named.Op.lower, Op.writeAddress, Setup.loopWrites]
  have start : ExactRun W (.atom op) m (m.update 21 1) 1 Setup.loopWrites := by
    refine ⟨Steps.atom op (by simp [op, Named.Op.lower]) safe, ?_, prefixIn_atom op written⟩
    exact (SameOutside.refl _ m).update written 1
  exact start

/-- An exact-count refinement for the imported exponentiation text. -/
theorem power_exact (room : 256 < W.hi) (wide : w+1 ≤ (W.env 0).width)
    (x : m 20 = (w : ℤ)) :
    ∃ v, ExactRun W Setup.powText m v (1 + (w*(3+3)+3)) Setup.loopWrites ∧
      v 21 = (scale w : ℤ) := by
  have start := powerStart_exact m room
  obtain ⟨v, path, val⟩ := powerLoop_exact (m := m.update 21 1) (j := 0) (n := w) room
    (by omega) (by simp [Finsupp.update_apply, x]) (by simp [scale_eq])
  exact ⟨v, start.seq path, by simpa using val⟩

theorem start_exact (room : 256 < W.hi) (wide : w+1 ≤ (W.env 0).width)
    (hw : m 213 = (w : ℤ)) :
    ∃ v, ExactRun W (block startOps) m v 2 setupWrites ∧ v 20 = (w : ℤ) ∧ v 203 = 1 := by
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have ww : addressBits w ≤ (W.env 0).width := (Setup.size_self w).trans (by omega)
  have safe : safeBlock W startOps m := by
    simp [startOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, hw, one, ww]
    omega
  have writes : writesIn setupWrites startOps m := by
    simp [startOps, writesIn, Named.Op.lower, Op.writeAddress, mem_setup]
  refine ⟨_, ExactRun.ofBlock startOps safe writes, ?_⟩
  simp [startOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, hw]

private theorem prepare_exact (lay : Layout W src dst u d) (args : Args m src dst u d w)
    (wide : wordWidth w d ≤ (W.env 0).width) (val : m 21 = (scale w : ℤ)) (unit : m 203 = 1) :
    ∃ v, ExactRun W (block prepareOps) m v 6 setupWrites ∧
      Ready v dst u d w ∧ v 20 = (u : ℤ) := by
  have room := lay.room
  have dest := lay.destEnd
  unfold wordWidth at wide
  have hd := dim_le w d
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have ww : addressBits w ≤ (W.env 0).width := (Setup.size_self w).trans (by omega)
  have wd : addressBits d ≤ (W.env 0).width := (Setup.size_self d).trans (by omega)
  have ws : bits ((w : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ, Setup.bits_nat]
    exact (Setup.size_self _).trans (by omega)
  have wk : addressBits dst ≤ (W.env 0).width := address_word (by omega)
  have wu : addressBits u ≤ (W.env 0).width := address_word lay.count
  have wb : addressBits (scale w) = w+1 := scale_width w
  have safe : safeBlock W prepareOps m := by
    simp [prepareOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, val, unit, args.dest, args.rows,
      args.exponent, args.dim, wb, one, ww, wd, ws, wk, wu]
    omega
  have writes : writesIn setupWrites prepareOps m := by
    simp [prepareOps, writesIn, Named.Op.lower, Op.writeAddress, mem_setup]
  refine ⟨_, ExactRun.ofBlock prepareOps safe writes, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [prepareOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      val, unit, args.dest, args.rows, args.exponent, args.dim, radix, keyBits]

theorem setup_exact (lay : Layout W src dst u d) (args : Args m src dst u d w)
    (wide : wordWidth w d ≤ (W.env 0).width) :
    ∃ v, ExactRun W setupText m v (setupTicks w) setupWrites ∧
      Ready v dst u d w ∧ v 20 = (u : ℤ) := by
  have hw : w+1 ≤ (W.env 0).width := by unfold wordWidth at wide; omega
  obtain ⟨s, first, x, one⟩ := start_exact lay.room hw args.exponent
  obtain ⟨v, pow, val⟩ := power_exact lay.room hw x
  have unit := (pow.frame 203 (by decide)).trans one
  have sub : Setup.loopWrites ⊆ setupWrites := by
    simp [Setup.loopWrites, Finset.insert_subset_iff, mem_setup]
  have fr := first.frame.trans (pow.frame.mono sub)
  have args' : Args v src dst u d w :=
    ⟨(fr 210 (by decide)).trans args.source, (fr 211 (by decide)).trans args.rows,
     (fr 212 (by decide)).trans args.dim, (fr 213 (by decide)).trans args.exponent,
     (fr 214 (by decide)).trans args.dest⟩
  obtain ⟨z, prep, post⟩ := prepare_exact lay args' wide val unit
  exact ⟨z, first.seq ((pow.enlarge sub).seq prep), post⟩

#print axioms power_exact
#print axioms setup_exact

end CVPRelease.PackRows
