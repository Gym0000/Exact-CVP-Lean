import ExactCVP.ReleaseRecoverRowsFrame

/-! # Indirect loads for the seven words in the resident header -/
namespace CVPRelease.RecoverRows

open Spec (Coeff)
open CVP.Checks.AVW.Vectors (TripleIndex)
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, Program → Prog, State → Cpu, run → runRAM
open Edge (ExactRun)

variable {a b c n q w pad : ℕ} {R : Twice.Tables n a b c} {h : Coeff n}
  {p : TripleIndex a b c} {m u : Mem} {W : Window}
variable {D : Arrays n a b q} {L : Bases}
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp, writeAddress → writeAddr

open LinftySVP.Algorithm renaming addressBits → addrBits

theorem addr {i : ℕ} (e : i ≤ W.hi) : addrBits i ≤ (W.env 0).width := address_word e

structure Registers (L : Bases) (n : ℕ) (m : Mem) : Prop where
  dim : m 20 = (n : ℤ)
  x : m 21 = (L.x : ℤ)
  mid : m 22 = (L.mid : ℤ)
  diff : m 23 = (L.diff : ℤ)
  other : m 24 = (L.other : ℤ)
  shift : m 25 = (L.shift : ℤ)
  dst : m 26 = (L.dst : ℤ)
  one : m 27 = 1
  two : m 28 = 2

theorem header_exact (l : Layout L pad n a b c q) (t : pad ≤ W.hi) (hd : Header L n m) :
    ∃ u, ExactRun W (.seq (block headOps) (block tailOps)) m u 16 (rg 20 9) ∧
      Registers L n u := by
  have top := l.high.trans t
  have wn := addr (W := W) (l.dim.trans t)
  have wx := addr (W := W) (l.x.start.trans t)
  have wm := addr (W := W) (l.mid.start.trans t)
  have wd := addr (W := W) (l.diff.start.trans t)
  have wo := addr (W := W) (l.other.start.trans t)
  have wh := addr (W := W) (l.shift.start.trans t)
  have wt := addr (W := W) (l.dst.start.trans t)
  have small : 9 ≤ (W.env 0).width := address_word (i := 265) top
  have safe : safeBlock W headOps m := by
    simp [headOps,safeBlock,safeOp,Named.Op.lower,instr,evalOp,operands,
      memoryAddresses,Finsupp.update_apply,hd.dim,hd.x,hd.mid,hd.diff]
    repeat' apply And.intro
    all_goals first | exact small | assumption | omega
  have wr : writesIn (rg 20 9) headOps m := by
    simp [headOps,writesIn,Named.Op.lower,writeAddr,mem_rg]
  have front := ExactRun.ofBlock _ safe wr
  have hd' := hd.keep (u := evalBlock headOps m)
    (fun i lo _ => front.frame i (by rw [mem_rg]; omega))
  have safe' : safeBlock W tailOps (evalBlock headOps m) := by
    simp [tailOps,safeBlock,safeOp,Named.Op.lower,instr,evalOp,operands,
      memoryAddresses,Finsupp.update_apply,hd'.other,hd'.shift,hd'.dst]
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact (show 2 ≤ (W.env 0).width by omega)
      | exact (show 1 ≤ (W.env 0).width by omega)
      | omega
  have wr' : writesIn (rg 20 9) tailOps (evalBlock headOps m) := by
    simp [tailOps,writesIn,Named.Op.lower,writeAddr,mem_rg]
  refine ⟨_,front.seq (ExactRun.ofBlock _ safe' wr'),?_⟩
  constructor <;> simp [headOps,tailOps,evalBlock,Named.Op.lower,evalOp,Finsupp.update_apply,
    hd.dim,hd.x,hd.mid,hd.diff,hd.other,hd.shift,hd.dst]

#print axioms header_exact

end CVPRelease.RecoverRows
