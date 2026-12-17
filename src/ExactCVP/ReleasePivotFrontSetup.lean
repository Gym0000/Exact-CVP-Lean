import ExactCVP.ReleasePivotUse
import ExactCVP.ReleaseFlagLayout

/-! # Paid descriptors for the suffix pivot

The only scratch used by the prologue consists of its four outputs. The two
squares use the original suffix length and the caller's full dimension.
-/

namespace CVPRelease.PivotFront

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming State → RamState, Program → Prog, run → ramRun,
  Memory → Mem, bits → ramBits

/-- The completion has a vector reservation of r words and a square of r² words. -/
def dst (F r : ℕ) := F + r + r*r

/-- Exclusive end of the row-major block. -/
def stop (F r n : ℕ) := dst F r + n*n

/-- Reuse 239 first as zero, then for n² and finally for the next free address. -/
def setupOps : Ops :=
  [.const ⟨239,by decide⟩ 0,
   .add ⟨200,by decide⟩ ⟨240,by decide⟩ ⟨239,by decide⟩,
   .add ⟨201,by decide⟩ ⟨247,by decide⟩ ⟨239,by decide⟩,
   .mul ⟨202,by decide⟩ ⟨50,by decide⟩ ⟨50,by decide⟩,
   .add ⟨202,by decide⟩ ⟨52,by decide⟩ ⟨202,by decide⟩,
   .mul ⟨239,by decide⟩ ⟨200,by decide⟩ ⟨200,by decide⟩,
   .add ⟨239,by decide⟩ ⟨202,by decide⟩ ⟨239,by decide⟩]

def setupText : Text := block setupOps

def text : Text := .seq setupText PivotUse.sourceText

def program (pc : ℕ) : Prog := fragment ctl (lowered text) pc

def setupWrites : Finset ℕ := {200,201,202,239}

theorem setup_size : (lowered setupText).size = 7 := rfl

theorem program_eq (pc : ℕ) :
    program pc = fragment ctl (lowered setupText) pc ++ PivotUse.sourceProgram (pc+7) := by
  change fragment ctl (.seq (lowered setupText) (lowered PivotUse.sourceText)) pc = _
  exact LinftySVP.Algorithm.Structured.fragment_seq ctl _ _ pc

theorem coinFree : RSA.Machine.Primitives.coinFree (lowered text) = true :=
  coinFree_seq (a := setupText) (by decide +kernel) PivotUse.source_coinFree

variable {W : Window} {F r n : ℕ} {i : Fin n} {s : Mem}

/-- The exact seven instructions set the three descriptors and the free pointer.
No earlier value of any destination register is read. -/
theorem setup_exact (high : 258 ≤ F) (cap : stop F r n ≤ W.hi)
    (rank : s 240 = n) (cut : s 247 = i.val)
    (len : s 50 = r) (mat : s 52 = (F+r : ℕ)) :
    Edge.ExactRun W setupText s (evalBlock setupOps s) 7 setupWrites ∧
    PivotUse.Header (dst F r) i (evalBlock setupOps s) ∧
    evalBlock setupOps s 239 = stop F r n := by
  have nn := Nat.le_mul_self n
  unfold stop dst at cap
  have nw := address_word (w := W) (i := n) (by omega)
  have iw := address_word (w := W) (i := i.val) (by omega)
  have rwid := address_word (w := W) (i := r) (by omega)
  have mw := address_word (w := W) (i := F+r) (by omega)
  have sq := address_word (w := W) (i := r*r) (by omega)
  have pw := address_word (w := W) (i := F+r+r*r) (by omega)
  have full := address_word (w := W) (i := n*n) (by omega)
  have safe : safeBlock W setupOps s := by
    simp [setupOps,safeBlock,safeOp,Named.Op.lower,bank,
      LinftySVP.Algorithm.Structured.Op.instruction,LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,rank,cut,len,mat]
    simp at nw iw rwid mw sq pw full
    omega
  have wr : writesIn setupWrites setupOps s := by
    simp [setupOps,setupWrites,writesIn,Named.Op.lower,bank,
      LinftySVP.Algorithm.Structured.Op.writeAddress]
  refine ⟨Edge.ExactRun.ofBlock setupOps safe wr, ⟨?_,?_,?_⟩, ?_⟩
  all_goals simp [setupOps,evalBlock,Named.Op.lower,bank,
    LinftySVP.Algorithm.Structured.Op.eval,Finsupp.update_apply,rank,cut,len,mat,stop,dst]

#print axioms setupOps
#print axioms setupText
#print axioms text
#print axioms program
#print axioms program_eq
#print axioms coinFree
#print axioms setup_exact

end CVPRelease.PivotFront
