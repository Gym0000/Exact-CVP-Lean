import ExactCVP.ReleaseBatchPickRate
import ExactCVP.ReleaseFlagLayout
import ExactCVP.ReleaseColumnGate
import ExactCVP.ReleaseGramEnvelope

/-! # Fixed greedy loop in the final image, including an actual zero-rank bypass -/
namespace CVPRelease.FlagImage
open LinftySVP.Algorithm (Program State run addressBits WellFormed)
open LinftySVP.Algorithm.Structured (testState testState_pc)
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)

structure Fragments where
  setup : ℕ → Program
  project : ℕ → Program
  update : ℕ → Program
  tail : Schedule → Program → Program → ℕ → Program

variable (p : Fragments)

def guardPC := 261 + (p.setup 261).length
def headPC := guardPC p + 2
def batchPC := headPC p + (p.project (headPC p)).length
def updatePC (S : Program) := batchPC p + (BatchPick.program (batchPC p) S).length
def repeatPC (S : Program) := updatePC p S + (p.update (updatePC p S)).length
def tailPC (S : Program) := repeatPC p S + 1

def guard (S : Program) : Program := [.jmpPos 248 (headPC p),.jmpPos 254 (tailPC p S)]
def repeatCode : Program := [.jmpPos 248 (headPC p)]

def outer (S : Program) : Program :=
  p.setup 261 ++ (guard p S ++ (p.project (headPC p) ++
    (BatchPick.program (batchPC p) S ++ (p.update (updatePC p S) ++ repeatCode p))))

def body : Spec.Builder := fun c S Z =>
  outer p S ++ p.tail c S Z (tailPC p S)

def link : Spec.Builder := ColumnGate.link (body p)

theorem tail_eq (S : Program) : tailPC p S = 261 + (outer p S).length := by
  simp only [outer,tailPC,repeatPC,updatePC,batchPC,headPC,guardPC,guard,repeatCode,
    List.length_append,List.length_cons,List.length_nil]
  omega

theorem length (c : Schedule) (S Z : Program) :
    (link p c S Z).length = 611 + (p.setup 261).length + (p.project (headPC p)).length +
      16*S.length + (p.update (updatePC p S)).length + (p.tail c S Z (tailPC p S)).length := by
  rw [link,ColumnGate.length]
  simp only [body,outer,guard,repeatCode,List.length_append,List.length_cons,
    List.length_nil,BatchPick.length]
  omega

structure Sites (H S : Program) : Prop where
  setup : Guest.Placed H 261 (p.setup 261)
  test : H[guardPC p]? = some (.jmpPos 248 (headPC p))
  skip : H[guardPC p+1]? = some (.jmpPos 254 (tailPC p S))
  project : Guest.Placed H (headPC p) (p.project (headPC p))
  batch : Guest.Placed H (batchPC p) (BatchPick.program (batchPC p) S)
  update : Guest.Placed H (updatePC p S) (p.update (updatePC p S))
  back : H[repeatPC p S]? = some (.jmpPos 248 (headPC p))

variable {p} {H S Z : Program} {s : State} {c : Schedule} {m n : ℕ}

theorem split (pl : Guest.Placed H 261 (body p c S Z)) :
    Sites p H S ∧ Guest.Placed H (tailPC p S) (p.tail c S Z (tailPC p S)) := by
  have tail := Compile.placed_right (show Guest.Placed H 261
    (outer p S ++ p.tail c S Z (tailPC p S)) from pl)
  rw [← tail_eq] at tail
  have pre := Compile.placed_left (show Guest.Placed H 261
    (outer p S ++ p.tail c S Z (tailPC p S)) from pl)
  unfold outer at pre
  have g := Compile.placed_right pre
  have flag := Compile.placed_left g
  have Q := Compile.placed_right g
  have call := Compile.placed_right Q
  have post := Compile.placed_right call
  have branch := Compile.placed_right post
  exact ⟨⟨Compile.placed_left pre,flag 0 (by simp [guard]),flag 1 (by simp [guard]),
    Compile.placed_left Q,Compile.placed_left call,Compile.placed_left post,
    branch 0 (by simp [repeatCode])⟩,tail⟩

def site (p : Fragments) (S : Program) (n i : ℕ) :=
  if i < n then headPC p else tailPC p S

def guardFee (p : Fragments) (S : Program) (n : ℕ) :=
  20 + addressBits (headPC p) + addressBits (tailPC p S) + addressBits n

theorem enter (loc : Sites p H S) (start : s.pc = guardPC p) (live : s.halted = false)
    (rank : s.mem 248 = (n:ℤ)) (one : s.mem 254 = 1) :
    ∃ t k, run H k s = PMF.pure t ∧ k ≤ guardFee p S n ∧
      t.time ≤ s.time+guardFee p S n ∧ t.pc = site p S n 0 ∧ t.halted = false ∧ t.mem = s.mem := by
  have test : Clear.Path H s (testState 248 (headPC p) s) 1
      (9+addressBits (headPC p)+addressBits n) ∅ :=
    Clear.Path.jump live (by rw [start]; exact loc.test) rank
  by_cases pos : 0 < n
  · refine ⟨_,_,test.run_eq,by unfold guardFee; omega,?_,?_,test.live,rfl⟩
    · rw [test.time]; unfold guardFee; omega
    · rw [testState_pc,rank,ite_eq_left (by omega),site,ite_eq_left pos]
  · have go : (testState 248 (headPC p) s).pc = guardPC p+1 := by
      rw [testState_pc,rank,ite_eq_right (by omega),start]
    have jump := Clear.Path.jump (E:=∅) (r:=254) (target:=tailPC p S) (value:=1)
      test.live (by rw [go]; exact loc.skip) (show s.mem 254 = ((1:ℕ):ℤ) from one)
    have done := test.join jump
    refine ⟨_,_,done.run_eq,by unfold guardFee; omega,?_,?_,done.live,rfl⟩
    · rw [done.time]; unfold guardFee
      rw [show addressBits 254 = 8 by decide,show addressBits 1 = 1 by decide]; omega
    · rw [testState_pc,site,ite_eq_right pos,ite_eq_left]
      change 0 < s.mem 254
      omega

theorem back (loc : Sites p H S) (start : s.pc = repeatPC p S) (live : s.halted = false)
    (i : ℕ) (rem : s.mem 248 = ((n-i : ℕ):ℤ)) :
    ∃ t, run H 1 s = PMF.pure t ∧ t.time ≤ s.time+guardFee p S n ∧
      t.pc = site p S n i ∧ t.halted = false ∧ t.mem = s.mem := by
  have jump : Clear.Path H s (testState 248 (headPC p) s) 1
      (9+addressBits (headPC p)+addressBits (n-i)) ∅ :=
    Clear.Path.jump live (by rw [start]; exact loc.back) rem
  refine ⟨_,jump.run_eq,?_,?_,jump.live,rfl⟩
  · rw [jump.time]
    have le : addressBits (n-i) ≤ addressBits n := Nat.size_le_size (Nat.sub_le ..)
    unfold guardFee; omega
  · rw [testState_pc,rem,site,tailPC,start]
    split <;> split <;> omega

#print axioms link
#print axioms outer
#print axioms split
#print axioms enter
#print axioms back
end CVPRelease.FlagImage
