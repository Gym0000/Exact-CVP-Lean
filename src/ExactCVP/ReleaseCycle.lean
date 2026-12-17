import ExactCVP.ReleaseWalkInit
import ExactCVP.ReleaseVoteEnter
import ExactCVP.ReleaseWalkAdvance

/-!
# Closed back edge of the physical signed search

The positive padded side in 211 supplies the unconditional transfer.  The
test at the head jumps over the entire body for both termination modes.
The only copy of the decision code is in the body, including its vote.
-/
namespace CVPRelease.Cycle

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open Guest
open Adaptive (Move Charge)
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum

def finishPC (pc len : ℕ) := pc + (234+16*len)
def votePC (pc : ℕ) := pc+1+119
def advancePC (pc len : ℕ) := pc+1+(175+16*len)

def loop (pc : ℕ) (Z : Program) : Program :=
  [.jmpPos 255 (finishPC pc Z.length)] ++
    (VoteEnter.linked (pc+1) Z ++ (WalkAdvance.code ++ [.jmpPos 211 pc]))

theorem length_loop (pc : ℕ) (Z : Program) :
    (loop pc Z).length = 234+16*Z.length := by
  simp only [loop,List.length_append,List.length_cons,List.length_nil,VoteEnter.linked_length,
    WalkAdvance.code_length,WalkAdvance.ticks]
  omega

variable {H Z : Program} {pc h P N p F k base dst r : ℕ} {s t z : State}
    {a : WalkState.State} {x : Block N} {hN : 0 < N}
    {E D : Finset ℕ} {u v b c : Charge}

structure Parts (H : Program) (pc : ℕ) (Z : Program) : Prop where
  test : H[pc]? = some (.jmpPos 255 (finishPC pc Z.length))
  service : Guest.Placed H (pc+1) (VoteEnter.linked (pc+1) Z)
  update : Guest.Placed H (advancePC pc Z.length) WalkAdvance.code
  back : H[advancePC pc Z.length + WalkAdvance.ticks]? = some (.jmpPos 211 pc)

theorem parts (pl : Guest.Placed H pc (loop pc Z)) : Parts H pc Z := by
  unfold loop at pl
  have one := Compile.placed_right pl
  change Guest.Placed H (pc+1) _ at one
  have two := Compile.placed_right one
  rw [VoteEnter.linked_length] at two
  have three := Compile.placed_right two
  rw [WalkAdvance.code_length] at three
  exact ⟨pl 0 (by simp),Compile.placed_left one,Compile.placed_left two,three 0 (by simp)⟩

def add (u v : Charge) : Charge := ⟨u.ticks+v.ticks,u.time+v.time⟩

theorem join (l : Move H E b s t u) (r : Move H D c t z v)
    {W : Finset ℕ} (lh : E ⊆ W) (rh : D ⊆ W) : Move H W (add b c) s z (add u v) :=
  ⟨(l.path.enlarge lh).join (r.path.enlarge rh),
    Nat.add_le_add l.bound.1 r.bound.1,Nat.add_le_add l.bound.2 r.bound.2⟩

def testCap (pc len : ℕ) : Charge := ⟨1,11+addressBits (finishPC pc len)⟩
def backCap (pc P : ℕ) : Charge := ⟨1,9+addressBits pc+addressBits P⟩

theorem test (site : Parts H pc Z) (live : s.halted = false) (atPC : s.pc = pc)
    (cursor : a.At h P s.mem) (W : Finset ℕ) :
    ∃ t d, Move H W (testCap pc Z.length) s t d ∧ t.mem = s.mem ∧
      (a.phase = .ask → t.pc = pc+1) ∧ (a.phase ≠ .ask → t.pc = finishPC pc Z.length) := by
  let dest := finishPC pc Z.length
  have path : Clear.Path H s (testState 255 dest s) 1
      (9+addressBits dest+addressBits a.phase.code) W :=
    Clear.Path.jump live (by rw [atPC]; exact site.test) cursor.phase
  have hb : addressBits a.phase.code ≤ 2 := by cases a.phase <;> decide
  refine ⟨_,⟨1,9+addressBits dest+addressBits a.phase.code⟩,
    ⟨path,le_rfl,?_⟩,rfl,?_,?_⟩
  · change 9+addressBits dest+addressBits a.phase.code ≤ 11+addressBits dest
    omega
  · intro ask
    simp [testState_pc,cursor.phase,ask,WalkState.Phase.code,atPC]
  · intro stop
    rw [testState_pc,cursor.phase,ite_eq_left]
    cases e : a.phase with
    | ask => contradiction
    | abort | finish => decide

theorem back (site : Parts H pc Z) (live : s.halted = false)
    (start : s.pc = advancePC pc Z.length + WalkAdvance.ticks)
    (side : s.mem 211 = (P:ℤ)) (hp : 2 ≤ P) (W : Finset ℕ) :
    ∃ t, Move H W (backCap pc P) s t (backCap pc P) ∧ t.pc = pc ∧ t.mem = s.mem := by
  have path : Clear.Path H s (testState 211 pc s) 1 (9+addressBits pc+addressBits P) W :=
    Clear.Path.jump live (by rw [start]; exact site.back) side
  exact ⟨_, ⟨path,le_rfl,le_rfl⟩,by rw [testState_pc,side,ite_eq_left (by omega)],rfl⟩

/-- Extra caller data at all dispatch heads. -/
structure Head (pc p F k : ℕ) (z : State) : Prop where
  here : z.pc = pc
  dest : z.mem 204 = p
  rounds : z.mem 218 = (Vote.repetitions k : ℤ)
  ptr : z.mem 219 = p
  bank : z.mem 220 = F
  clean : Guest.Clean F z.mem

def enter (pc len h P p : ℕ) :=
  add (testCap pc len) (VoteEnter.charge (VoteEnter.window h P p) (votePC pc) P)

def leave (pc h P : ℕ) := add (WalkAdvance.budget h P) (backCap pc P)

def budget (pc h P k F p : ℕ) (Z : Program) (T : ℕ → ℕ) (tail : Charge) : Adaptive.Budget :=
  ⟨enter pc Z.length h P p, VoteEnter.guestCharge Z T k F p (votePC pc) P,
    leave pc h P,add (testCap pc Z.length) tail⟩

end CVPRelease.Cycle
