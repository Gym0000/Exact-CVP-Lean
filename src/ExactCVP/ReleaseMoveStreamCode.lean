import ExactCVP.ReleaseMoveOne
import ExactCVP.ReleaseTraverse
import ExactCVP.ReleaseForestInput

/-! # The fixed image and its two straight-line blocks

Register 105 is consumed once. The only loop variable surviving the draw
outside the draw's own ABI is the word immediately preceding the matrix.
The transfer at the end tests the just-decremented count.
-/

namespace CVPRelease.MoveStream

open LinftySVP.Algorithm (Memory Program State WellFormed run run_add addressBits bits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length testState testState_pc)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis Coeff)
open MatVec (Mat)
open CVPRelease.Flow (Exit Segment)
open CVP.Parameters (Cost)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.Structured.Named.Op (lower)

def initOps : Ops :=
  [.const r[20] 1, .sub r[21] r[101] r[20], .store r[21] r[105]]

def advanceOps : Ops :=
  [.const r[20] 1, .sub r[21] r[101] r[20], .load r[22] r[21],
   .sub r[22] r[22] r[20], .store r[21] r[22], .add r[104] r[104] r[210]]

def initText : Text := block initOps
def advanceText : Text := block advanceOps
def initProgram (pc : ℕ) : Program := fragment ctl (lowered initText) pc
def advanceProgram (pc : ℕ) : Program := fragment ctl (lowered advanceText) pc
def initWrites (b : ℕ) : Finset ℕ := {20,21,b-1}
def advanceWrites (b : ℕ) : Finset ℕ := {20,21,22,104,b-1}

theorem init_size : (lowered initText).size = 3 := rfl
theorem advance_size : (lowered advanceText).size = 6 := rfl
theorem init_det : coinFree (lowered initText) = true := rfl
theorem advance_det : coinFree (lowered advanceText) = true := rfl

/-- All offsets below are relative to the head, three words past entry. -/
def resetPC (pc : ℕ) (S : Program) := pc + (MoveOne.code pc S).length
def advancePC (pc : ℕ) (S : Program) := resetPC pc S + 13
def testPC (pc : ℕ) (S : Program) := advancePC pc S + 6
def endPC (pc : ℕ) (S : Program) := testPC pc S + 1

def loop (pc : ℕ) (S : Program) : Program :=
  MoveOne.code pc S ++ (MoveOne.resetProgram (resetPC pc S) ++
    (advanceProgram (advancePC pc S) ++ [.jmpPos 22 pc]))

def code (pc : ℕ) (S : Program) : Program := initProgram pc ++ loop (pc+3) S

theorem length (pc : ℕ) (S : Program) : (code pc S).length = 844 + 16*S.length := by
  simp only [code,loop,List.length_append,MoveOne.length,initProgram,advanceProgram,
    MoveOne.resetProgram,fragment_length,init_size,advance_size,MoveOne.reset_size,
    List.length_cons,List.length_nil]
  omega

theorem end_eq (pc : ℕ) (S : Program) : endPC (pc+3) S = pc + (code pc S).length := by
  rw [endPC,testPC,advancePC,resetPC,MoveOne.length,length]
  omega

theorem embedded (pre S post : Program) :
    At (pre ++ code pre.length S ++ post) pre.length (code pre.length S) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

variable {pc P b o m n k h u : ℕ} {a : Memory} {H S : Program} {W : Window}
  {s : State} {e : ℤ} {X : Mat m n}

structure Sites (H S : Program) (pc : ℕ) : Prop where
  draw : At H pc (MoveOne.code pc S)
  reset : At H (resetPC pc S) (MoveOne.resetProgram (resetPC pc S))
  advance : At H (advancePC pc S) (advanceProgram (advancePC pc S))
  test : H[testPC pc S]? = some (.jmpPos 22 pc)

theorem parts (site : At H pc (code pc S)) :
    At H pc (initProgram pc) ∧ Sites H S (pc+3) := by
  unfold code at site
  have head := site.right
  rw [initProgram,fragment_length,init_size,loop] at head
  have reset := head.right
  have advance := reset.right
  rw [MoveOne.resetProgram,fragment_length,MoveOne.reset_size] at advance
  have test := advance.right
  rw [advanceProgram,fragment_length,advance_size] at test
  exact ⟨site.left,head.left,reset.left,advance.left,test 0 (by change 0 < 1; decide)⟩

theorem init_exact (lo : 258 ≤ b-1) (hi : b ≤ W.hi) (bound : k ≤ W.hi)
    (source : a 101 = (b : ℤ)) (count : a 105 = (k : ℤ)) :
    ∃ t, Edge.ExactRun W initText a t 3 (initWrites b) ∧ t (b-1) = (k : ℤ) := by
  have addr : ((b : ℤ)-1).toNat = b-1 := by omega
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wb := address_word hi
  have wk := address_word bound
  have ws := address_word (w := W) (i := b-1) (by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_one] at ws
  simp at wb wk
  have safe : safeBlock W initOps a := by
    simp [initOps,safeBlock,safeOp,lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,source,count,addr,one,wb,wk,ws]
    omega
  have wr : writesIn (initWrites b) initOps a := by
    simp [writesIn,initOps,initWrites,lower,writeAddress,eval,Finsupp.update_apply,source,addr]
  refine ⟨_,Edge.ExactRun.ofBlock _ safe wr,?_⟩
  simp [initOps,evalBlock,lower,eval,Finsupp.update_apply,source,count,addr]

theorem advance_exact (lo : 258 ≤ b-1) (hi : b ≤ W.hi) (out : o+n ≤ W.hi)
    (bound : k+1 ≤ W.hi) (source : a 101 = (b : ℤ)) (rank : a 210 = (n : ℤ))
    (dest : a 104 = (o : ℤ)) (count : a (b-1) = ((k+1 : ℕ) : ℤ)) :
    ∃ t, Edge.ExactRun W advanceText a t 6 (advanceWrites b) ∧
      t (b-1) = (k : ℤ) ∧ t 22 = (k : ℤ) ∧ t 104 = ((o+n : ℕ) : ℤ) := by
  have addr : ((b : ℤ)-1).toNat = b-1 := by omega
  have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wb := address_word hi
  have wk := address_word bound
  have wk' := address_word (w := W) (i := k) (by omega)
  have wn := address_word (w := W) (i := n) (by omega)
  have wo := address_word (w := W) (i := o) (by omega)
  have ws := address_word (w := W) (i := b-1) (by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_one] at ws
  simp only [Nat.cast_add,Nat.cast_one] at wk count
  have ne₁ : b-1 ≠ 20 := by omega
  have ne₂ : b-1 ≠ 21 := by omega
  have ne₃ : 22 ≠ b-1 := by omega
  have ne₄ : 104 ≠ b-1 := by omega
  have ne₅ : 210 ≠ b-1 := by omega
  simp at wb wk' wn wo
  have safe : safeBlock W advanceOps a := by
    simp [advanceOps,safeBlock,safeOp,lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,source,count,rank,dest,addr,ne₁,ne₂,ne₄,ne₅,one,wb,wk,wk',wn,wo,ws]
    omega
  have wr : writesIn (advanceWrites b) advanceOps a := by
    simp [writesIn,advanceOps,advanceWrites,lower,writeAddress,eval,Finsupp.update_apply,source,addr]
  refine ⟨_,Edge.ExactRun.ofBlock _ safe wr,?_,?_,?_⟩
  all_goals simp [advanceOps,evalBlock,lower,eval,Finsupp.update_apply,source,count,rank,dest,addr,
    ne₁,ne₂,ne₃,ne₄,ne₅,Ne.symm ne₄]

end CVPRelease.MoveStream
