import ExactCVP.ReleaseNextTurnBranches

/-! # The continuation contracts

Actions are specifications of the current RAM words. They never enter the
program. In particular equality of two fractions has no control significance.
-/

namespace CVPRelease.NextTurn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open scoped RSA.Machine.Primitives
open TurnTable (Request)
open Edge (Log)
open GridRAM (PairAt)
open FlagImage (Local)
open DenomRAM (addrLen addrLen_eq)

/-- Only the operands live on this particular branch. -/
inductive Action where
  | done
  | pick (F n : ℕ)
  | direct (x : ℕ) (q : Grid.Width)
  | hot (x y : ℕ) (u q : Grid.Width) (L : ℕ)

namespace Action

def wire : Action → Option Request
  | done => none
  | pick .. => some TurnTable.fallback
  | direct x _ => some ⟨1,x,0⟩
  | hot x y .. => some ⟨2,x,y⟩

def target (e : Exits) : Action → ℕ
  | done => e.donePC
  | pick .. => e.pickedPC
  | direct .. => e.directPC
  | hot .. => e.hotPC

def trace (d : ℕ) : Action → Log
  | done => doneLog
  | pick .. => headLog d TurnTable.fallback ++ ([none,none,none] ++ [none])
  | direct x q => selectLog d ⟨1,x,0⟩ ++ (directLog x q ++ [none])
  | hot x y u q _ => selectLog d ⟨2,x,y⟩ ++ (hotLog x y u q ++ [none])

def ticks : Action → ℕ
  | done => 3
  | pick .. => 15
  | direct .. => 18
  | hot .. => 21

theorem length (a : Action) (d : ℕ) : (a.trace d).length = a.ticks := by cases a <;> rfl

def writes : Action → Finset ℕ
  | done => {20}
  | pick .. => fetchWrites ∪ pickWrites
  | direct .. => fetchWrites ∪ directWrites
  | hot .. => fetchWrites ∪ hotWrites

def reads (d : ℕ) : Action → Finset ℕ
  | done => {151,20}
  | pick .. => fetchReads d ∪ (pickReads ∪ {20})
  | direct x _ => selectReads d ∪ (directReads x ∪ {20})
  | hot x y .. => selectReads d ∪ (hotReads x y ∪ {20})

/-- Sum of binary lengths. Only the PC and the selected continuation
are charged in addition to the actual data inputs. -/
def width (pc : ℕ) (e : Exits) (d count : ℕ) : Action → ℕ
  | done => doneBits pc e.donePC
  | pick F n => addrLen pc + addrLen e.pickedPC + addrLen d + addrLen count +
      addrLen F + addrLen n
  | direct x q => addrLen pc + addrLen e.directPC + addrLen d + addrLen count +
      addrLen x + addrLen q.1 + addrLen q.2
  | hot x y u q L => addrLen pc + addrLen e.hotPC + addrLen d + addrLen count +
      addrLen x + addrLen y + addrLen u.1 + addrLen u.2 + addrLen q.1 + addrLen q.2 + addrLen L

def fee (pc : ℕ) (e : Exits) (d count : ℕ) (a : Action) :=
  budget (a.width pc e d count) a.ticks

def advance : Action → ℕ
  | done => 0
  | _ => 3

/-- External controls may coincide. The chosen branch is determined by
the counter and the descriptor alone. -/
def output (m v : Memory) : Action → Prop
  | done => v 150 = m 150 ∧ v 212 = m 212
  | pick F n => v 217 = (F:ℤ) ∧ v 225 = ((F+n:ℕ):ℤ) ∧ v 212 = ((F+n:ℕ):ℤ) ∧
      v 240 = (n:ℤ) ∧ 258 ≤ F ∧ Edge.RowAt v F (fun _ : Fin n => 0) ∧
      WordsAt v F (List.replicate n 0) ∧ Guest.Clean (F+n) v
  | direct x q => v 212 = m 212 ∧ Row v x q ∧ PairAt v 152 q ∧ PairAt v 154 (0,1) ∧
      GridArgs.ratioAt v 152 = GridSolve.decode q ∧ GridArgs.ratioAt v 154 = 0
  | hot x y u q L => v 212 = m 212 ∧ Row v x u ∧ Row v y q ∧
      PairAt v 152 q ∧ PairAt v 156 u ∧ PairAt v 154 (L*u.1,u.2) ∧ v 122 = (L:ℤ) ∧
      v 154 = v 122 * v 156 ∧ v 155 = v 157 ∧ 0 < v 155 ∧
      GridArgs.ratioAt v 152 = GridSolve.decode q ∧ GridArgs.ratioAt v 156 = GridSolve.decode u ∧
      GridArgs.ratioAt v 154 = GridArgs.margin m (GridSolve.decode u) ∧
      (v 154:ℚ) / (v 155:ℚ) = GridArgs.margin v (GridArgs.ratioAt v 156)

end Action

/-- Physical input for one branch. No assumptions on unused widths,
scratch, inactive continuations, or the rest of a pending stream. -/
inductive Input (m : Memory) (d : ℕ) : ℕ → Action → Prop where
  | done (base : m 150 = (d:ℤ)) (empty : m 151 = 0) : Input m d 0 .done
  | pick {k F n : ℕ} (h : Head d k TurnTable.fallback m) (free : m 212 = (F:ℤ))
      (rank : m 240 = (n:ℤ)) (high : 258 ≤ F) (clean : Guest.Clean F m) :
      Input m d (k+1) (.pick F n)
  | direct {k x : ℕ} {q : Grid.Width} (h : Head d k ⟨1,x,0⟩ m) (row : Row m x q) :
      Input m d (k+1) (.direct x q)
  | hot {k x y L : ℕ} {u q : Grid.Width} (h : Head d k ⟨2,x,y⟩ m)
      (first : Row m x u) (second : Row m y q) (tags : m 122 = (L:ℤ)) :
      Input m d (k+1) (.hot x y u q L)

structure Kept (a : Action) (m v : Memory) : Prop where
  low : ∀ i, 100 ≤ i → i ≤ 149 → v i = m i
  middle : ∀ i, 158 ≤ i → i ≤ 211 → v i = m i
  upper : ∀ i, 220 ≤ i → i ≤ 255 → i ≠ 225 → v i = m i
  other : (∀ F n, a ≠ .pick F n) → v 225 = m 225 ∧ v 212 = m 212 ∧ v 217 = m 217
  caller : v 257 = m 257
  high : ∀ i, 257 ≤ i → v i = m i

theorem kept {a : Action} {m v : Memory} (fr : SameOutside a.writes m v) : Kept a m v := by
  have h (i : ℕ) (hi : (100 ≤ i ∧ i ≤ 149) ∨ (158 ≤ i ∧ i ≤ 211) ∨
      (220 ≤ i ∧ i ≠ 225)) : v i = m i := by
    apply fr
    cases a <;> simp only [Action.writes,fetchWrites,pickWrites,directWrites,hotWrites,
      Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] <;> omega
  refine ⟨fun i l r => h i (by omega),fun i l r => h i (by omega),
    fun i l _ ne => h i (by omega),?_,h _ (by omega),fun i l => h i (by omega)⟩
  intro other
  cases a with
  | pick F n => exact (other F n rfl).elim
  | _ => exact ⟨fr _ (by rw [Action.writes]; decide),fr _ (by rw [Action.writes]; decide),fr _ (by rw [Action.writes]; decide)⟩

/-- One and the same state witnesses the paid execution, operational
observations, advanced header and semantic continuation contract. -/
structure Result (P : Program) (e : Exits) (s t : State) (d count : ℕ) (a : Action) : Prop where
  path : Exit P s t (a.target e) (a.width s.pc e d count) (a.trace d) (a.reads d) a.writes
  cursor : t.mem 150 = ((d+a.advance:ℕ):ℤ)
  remaining : t.mem 151 = ((count-1:ℕ):ℤ)
  out : a.output s.mem t.mem

namespace Result

variable {P : Program} {s t : State} {e : Exits} {a : Action} {d count : ℕ}
  (h : Result P e s t d count a)
include h

theorem localRun : Local P s t (a.fee s.pc e d count) := by
  have p := h.path.localRun
  rw [a.length] at p
  exact p

theorem law : run P a.ticks s = PMF.pure t := by rw [← a.length d]; exact h.path.law

theorem access : TapeRAM.Accesses P s a.ticks (a.reads d) a.writes := by
  rw [← a.length d]
  exact h.path.access

theorem frame : SameOutside a.writes s.mem t.mem := h.path.toPaid.frame

theorem preserved : Kept a s.mem t.mem := kept h.frame

theorem prefix_at {j : ℕ} {v : State} (hj : j ≤ a.ticks) (hv : v ∈ (run P j s).support) :
    v.halted = false ∧ SameOutside a.writes s.mem v.mem ∧ Kept a s.mem v.mem ∧
      v.time ≤ s.time + a.fee s.pc e d count := by
  obtain ⟨live,fr,pay⟩ := h.path.toPaid.prefix_at (hj.trans_eq (a.length d).symm) hv
  rw [a.length] at pay
  exact ⟨live,fr,kept fr,pay⟩

theorem resume (fuel : ℕ) : run P (a.ticks+fuel) s = run P fuel t := by
  rw [run_add,h.law,PMF.pure_bind]

theorem unique {v : State} (g : Result P e s v d count a) : t = v := by
  have seen : v ∈ (run P a.ticks s).support := by rw [g.law,PMF.mem_support_pure_iff]
  rwa [h.law,PMF.mem_support_pure_iff,eq_comm] at seen

end Result

#print axioms Action.trace
#print axioms Action.fee
#print axioms Result.localRun
#print axioms Result.prefix_at

end CVPRelease.NextTurn
