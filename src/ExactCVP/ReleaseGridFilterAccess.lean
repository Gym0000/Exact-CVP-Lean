import ExactCVP.ReleaseGridFilterGuard

/-! # Indirect transfer logs and the physical signed jump -/

namespace CVPRelease.GridFilter

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized)
open Spec (Basis)
open LevelReuse (Cache)
open Grid (Width)
open GridRAM (pack PairAt pairValue)
open ExpLoop (Exact)
open CVPBase (gsLengthSq)

variable {m n a p b d k j r : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {q : Width} {qs : List Width} {u v : Memory}
  {C : Cache n} {W : Window} {s z : State} {P : Program}

open Edge (Observed Log)
open Chunks (blockLog indirect Follows)
open LinftySVP.Algorithm (run_one deterministicState)

def reads (p : ℕ) (q : Width) : Log :=
  [some (.read p q.1), none, none, some (.read (p+1) q.2), none, none, none]

def stores (b : ℕ) (q : Width) : Log :=
  [some (.write b q.1), none, none, some (.write (b+1) q.2), none, none, none]

theorem fetch_log (hp : 257 ≤ p) (pair : PairAt u p q) (c : Cursor p j b k d u) :
    Observed (block fetchOps) u (reads p q) := by
  have eff : ((p:ℤ)+1).toNat = p+1 := by omega
  apply Observed.ops _ (by simp [fetchOps, Named.Op.lower])
  simp [fetchOps, reads, blockLog, Named.Op.lower, instruction, eval, indirect,
    Finsupp.update_apply, c.ptr, c.one, eff, show p+1 ≠ 212 by omega, show p+1 ≠ 112 by omega,
    pair.1, pair.2]

theorem emit_log (hb : 257 ≤ b) (c : Cursor p j b k d u)
    (num : u 212 = (q.1 : ℤ)) (den : u 213 = (q.2 : ℤ)) :
    Observed (block emitOps) u (stores b q) := by
  have eff : ((b:ℤ)+1).toNat = b+1 := by omega
  have ne (i : ℕ) (h : i ≤ 256) : i ≠ b := by omega
  apply Observed.ops _ (by simp [emitOps, Named.Op.lower])
  simp (disch := decide) [emitOps, stores, blockLog, Named.Op.lower, instruction, eval, indirect,
    Finsupp.update_apply, c.dest, c.one, num, den, eff, ne]

/-- The first state is just before the conditional jump. The second
is just after it, at the first store or directly at the back edge. -/
structure Decision (P : Program) (s : State) (r base d b : ℕ) (q : Width) (cut : ℕ)
    (test arm : State) : Prop where
  atTest : run P (r+1) s = PMF.pure test
  pc : test.pc = base+145
  jump : P[test.pc]? = some (.jmpPos 118 (base+155))
  difference : test.mem 118 = ((16*d : ℕ) : ℤ) - cut
  atArm : run P (r+2) s = PMF.pure arm
  live : arm.halted = false
  accepted : 16*d ≤ cut → arm.pc = base+146 ∧ Follows P arm (stores b q)
  rejected : cut < 16*d → arm.pc = base+155

theorem decision_at {cut : ℕ}
    (path : run P r s = PMF.pure z) (pc : z.pc = s.pc+144) (live : z.halted = false)
    (c : Cursor p j b k d z.mem) (hb : 257 ≤ b)
    (num : z.mem 212 = (q.1 : ℤ)) (den : z.mem 213 = (q.2 : ℤ))
    (lo : z.mem 51 = (cut : ℤ))
    (loc : At P z.pc (fragment ctl (lowered select) z.pc)) :
    ∃ test arm, Decision P s r s.pc d b q cut test arm := by
  have sub : P[z.pc]? = some (.sub 118 117 51) := by
    exact loc 0 (by change 0 < 11; decide)
  let test := deterministicState z (.sub 118 117 51)
  have pos : test.pc = s.pc+145 := by change z.pc+1 = _; rw [pc]
  have eq : test.mem 118 = ((16*d : ℕ) : ℤ) - cut := by
    change (z.mem.update 118 (z.mem 117 - z.mem 51)) 118 = _
    simp [c.threshold, lo]
  have atTest : run P (r+1) s = PMF.pure test := by
    rw [run_add, path, PMF.pure_bind, run_one, VarianceRAM.valid_step rfl live sub]
  have jump : P[test.pc]? = some (.jmpPos 118 (s.pc+155)) := by
    rw [pos, show s.pc+145 = z.pc+1 by omega, show s.pc+155 = z.pc+11 by omega]
    exact loc 1 (by change 1 < 11; decide)
  let arm := testState 118 (s.pc+155) test
  have atArm : run P (r+2) s = PMF.pure arm := by
    rw [show r+2 = r+1+1 by omega, run_add, atTest, PMF.pure_bind]
    exact LinftySVP.Layered.test_run rfl jump
  refine ⟨test, arm, atTest, pos, jump, eq, atArm, rfl, ?_, ?_⟩
  · intro yes
    have off : ¬0 < test.mem 118 := by omega
    have place : arm.pc = s.pc+146 := by
      simp [arm, LinftySVP.Algorithm.Structured.testState_pc, off, pos]
    have cur : Cursor p j b k d arm.mem := c.frame fun i hi => by
      change (z.mem.update 118 _) i = _
      rw [Finsupp.update_apply, ite_eq_right (show i ≠ 118 by omega)]
    refine ⟨place, emit_log hb cur (q := q) ?_ ?_ P arm rfl rfl ?_⟩
    · change (z.mem.update 118 _) 212 = _
      simpa only [Finsupp.update_apply, ite_eq_right (by decide : (212 : ℕ) ≠ 118)] using num
    · change (z.mem.update 118 _) 213 = _
      simpa only [Finsupp.update_apply, ite_eq_right (by decide : (213 : ℕ) ≠ 118)] using den
    · rw [place, show s.pc+146 = z.pc+1+1 by omega]
      exact (Returning.if_parts loc.second).2.1
  · intro no
    have on : 0 < test.mem 118 := by omega
    simp [arm, LinftySVP.Algorithm.Structured.testState_pc, on]

#print axioms fetch_log
#print axioms emit_log
#print axioms decision_at

end CVPRelease.GridFilter
