import ExactCVP.ReleaseCleanSetupCode

/-! # Operand and write certificates for the four straight-line blocks -/

namespace CVPRelease.CleanSetup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Scaled Phase phase_run)
open CleanList (representatives)
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

variable {D : Descriptor} {m n u w L k : ℕ} {W : Window}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {v y : Mem} {s z : CPU} {P : Prog}

abbrev Layout (W : Window) (D : Descriptor) (u m n : ℕ) :=
  CleanJoint.Layout W (bases D u n) (params D u n) (dst D u n) u m n

theorem load_run (l : Layout W D u m n) (a : Args D u m n v) :
    Runs W (block loadOps) v 8 loadRegs (fun y =>
      ScoreRAM.Args D.matrix D.target D.source m n y ∧
      y 215 = (u : ℤ) ∧ y 20 = (n : ℤ)) := by
  have room := l.original.score.room
  have wo : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wm : addrBits m ≤ (W.env 0).width :=
    address_word ((Nat.le_add_left ..).trans l.original.score.vEnd)
  have wn : addrBits n ≤ (W.env 0).width := address_word l.original.dim
  have wx : addrBits D.matrix ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans l.original.score.xEnd)
  have wv : addrBits D.target ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans l.original.score.vEnd)
  have wz : addrBits D.source ≤ (W.env 0).width :=
    address_word ((Nat.le_add_right ..).trans l.original.score.zEnd)
  have wu : addrBits u ≤ (W.env 0).width := address_word l.original.parity.win.keys.count
  refine Runs.block loadOps ?_ ?_ ⟨?_, ?_, ?_⟩
  · simp [loadOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, a.rows, a.cols, a.matrix, a.target,
      a.source, a.count, wo, wm, wn, wx, wv, wz, wu]
    omega
  · simp [loadOps, loadRegs, writesIn, Named.Op.lower, opWrite, mem_rg]
  · constructor <;> simp [loadOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply,
      a.rows, a.cols, a.matrix, a.target, a.source]
  all_goals simp [loadOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, a.count, a.cols]

structure Scalars (D : Descriptor) (v : Mem) : Prop where
  a : v 240 = (D.a : ℤ)
  d : v 241 = (D.d : ℤ)
  e : v 242 = D.e
  b : v 243 = D.b
  q : v 244 = D.q

theorem scalar_run (l : Layout W D u m n) (a : Args D u m n v)
    (wide : CleanJoint.width (params D u n) w m n ≤ W.width) :
    Runs W (block scalarOps) v 6 scalarRegs (Scalars D) := by
  have room := l.original.score.room
  have wo : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  simp only [CleanJoint.width, CleanJoint.payloadWidth, TrimRAM.Params.exp, params] at wide
  have wa : addrBits D.a ≤ (W.env 0).width :=
    data_word (z := D.a) ((Setup.size_self D.a).trans (by omega))
  have wd : addrBits D.d ≤ (W.env 0).width :=
    data_word (z := D.d) ((Setup.size_self D.d).trans (by omega))
  have we : bitCount D.e ≤ (W.env 0).width :=
    data_word (show D.e.natAbs.size ≤ W.width by omega)
  have wb : bitCount D.b ≤ (W.env 0).width :=
    data_word (show D.b.natAbs.size ≤ W.width by omega)
  have wq : bitCount D.q ≤ (W.env 0).width :=
    data_word (show D.q.natAbs.size ≤ W.width by omega)
  refine Runs.block scalarOps ?_ ?_ ?_
  · simp [scalarOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, a.a, a.d, a.e, a.b, a.q, wo, wa, wd, we, wb, wq]
    omega
  · simp [scalarOps, scalarRegs, writesIn, Named.Op.lower, opWrite, mem_rg]
  · constructor <;> simp [scalarOps, evalBlock, Named.Op.lower, evalOp,
      Finsupp.update_apply, a.a, a.d, a.e, a.b, a.q]

theorem index_run (l : Layout W D u m n) (a : Args D u m n v)
    (pow : v 21 = ((2^n : ℕ) : ℤ)) :
    Runs W (block indexOps) v 8 indexRegs (fun y =>
      y 216 = ((bases D u n).work.scores : ℤ) ∧ Represent.Extra (bases D u n) y) := by
  have room := l.original.score.room
  have wo : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have win := l.original.parity.win
  have wu : addrBits u ≤ (W.env 0).width := address_word win.keys.count
  have wk : addrBits (2^n) ≤ (W.env 0).width := address_word win.last.count
  have wf : addrBits D.free ≤ (W.env 0).width := address_word ((Nat.le_add_right ..).trans win.keys.bound)
  have ws := address_word ((Nat.le_add_right ..).trans win.scores.bound)
  have wl := address_word ((Nat.le_add_right ..).trans win.last.bound)
  have ww := address_word ((Nat.le_add_right ..).trans win.winner.bound)
  have wb := address_word ((Nat.le_add_right ..).trans win.best.bound)
  have wi := address_word ((Nat.le_add_right ..).trans win.out.bound)
  simp only [bases, Int.natCast_add] at ws wl ww wb wi
  generalize heq : (2^n : ℕ) = K at wk ww wb wi pow
  refine Runs.block indexOps ?_ ?_ ⟨?_, ?_⟩
  · simp [indexOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, a.count, a.free, pow,
      wo, wu, wf, ws, wl, ww, wb, wi, wk]
    omega
  · simp [indexOps, indexRegs, writesIn, Named.Op.lower, opWrite, mem_rg]
  · simp [indexOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, a.free, a.count, bases]
  · subst K
    constructor <;> simp [indexOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply,
      a.free, a.count, bases, pow]

theorem tail_run (l : Layout W D u m n) (a : Args D u m n v)
    (dest : v 235 = ((bases D u n).dest : ℤ)) :
    Runs W (block tailOps) v 5 tailRegs (fun y =>
      y 245 = ((params D u n).scores : ℤ) ∧ y 246 = ((params D u n).ids : ℤ) ∧
      y 247 = (dst D u n : ℤ) ∧ y 248 = (nextFree D u n : ℤ)) := by
  have room := l.original.score.room
  have wu : addrBits u ≤ (W.env 0).width := address_word l.original.parity.win.keys.count
  have wn : addrBits n ≤ (W.env 0).width := address_word l.original.dim
  have wd : addrBits (bases D u n).dest ≤ (W.env 0).width := address_word ((Nat.le_add_right ..).trans l.original.dest.bound)
  have wp := address_word l.original.dest.count
  have ws := address_word ((Nat.le_add_right ..).trans l.scoreEnd)
  have wi := address_word ((Nat.le_add_right ..).trans l.idsEnd)
  have wz := address_word ((Nat.le_add_right ..).trans l.destEnd)
  simp only [dst, params, Int.natCast_add, Int.natCast_mul] at wp ws wi wz
  refine Runs.block tailOps ?_ ?_ ?_
  · simp [tailOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, a.count, a.cols, dest, wu, wn, wd, wp, ws, wi, wz]
    omega
  · simp [tailOps, tailRegs, writesIn, Named.Op.lower, opWrite, mem_rg]
  · simp [tailOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, a.count, a.cols,
      dest, params, dst, nextFree]

#print axioms load_run
#print axioms scalar_run
#print axioms index_run
#print axioms tail_run

end CVPRelease.CleanSetup
