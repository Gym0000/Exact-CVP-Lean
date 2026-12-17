import ExactCVP.ReleaseForestState

/-! # One reusable site for a chronological forest of independent trees -/
namespace CVPRelease.ForestLoop
open LinftySVP.Algorithm (Memory Program State)
open FlagImage (Local Stage)
open SmallDispatch (branch branchFee)
open GDD.Prob (iidList)
open CVPRelease.Flow (Exit)

abbrev Kernel := ℕ → Program

def endPC (body : Kernel) (pc : ℕ) := pc+2+(body (pc+2)).length
def donePC (body : Kernel) (pc : ℕ) := endPC body pc+1

def guard (body : Kernel) (pc : ℕ) : Program :=
  [.jmpPos 119 (pc+2),.jmpPos 113 (donePC body pc)]
def code (body : Kernel) (pc : ℕ) :=
  guard body pc ++ (body (pc+2) ++ [.jmpPos 113 pc])

theorem length (body : Kernel) (pc : ℕ) :
    pc + (code body pc).length = donePC body pc := by
  rw [code,List.length_append,List.length_append,donePC,endPC]
  have l : (guard body pc).length = 2 := rfl
  rw [l];simp only [List.length_singleton];omega

structure Sites (P : Program) (body : Kernel) (pc : ℕ) : Prop where
  test : P[pc]? = some (.jmpPos 119 (pc+2))
  leave : P[pc+1]? = some (.jmpPos 113 (donePC body pc))
  visit : Guest.Placed P (pc+2) (body (pc+2))
  again : P[endPC body pc]? = some (.jmpPos 113 pc)

variable {t : Batch} {step left unit pc dest : ℕ} {s y z : State} {m : Memory} {xs ys : List t.Row}
    {P : Program} {body : Kernel} {p : PMF (List t.Row)}

theorem sites (site : Guest.Placed P pc (code body pc)) : Sites P body pc := by
  unfold code at site
  have first := Compile.placed_left site
  have second := Compile.placed_right site
  rw [show (guard body pc).length = 2 by rfl] at second
  exact ⟨first 0 (by simp [guard]),first 1 (by simp [guard]),
    Compile.placed_left second,Compile.placed_right second 0 (by simp)⟩

def AtPC (t : Batch) (m : Memory) (step pc left : ℕ) (xs : List t.Row) (s : State) :=
  s.pc = pc ∧ Ready t m step left xs s

def header (t : Batch) (pc : ℕ) := branchFee (pc+2) t.count.size
def skip (t : Batch) (step dest : ℕ) := branchFee dest (t.last step).size

def fee (t : Batch) (step unit pc : ℕ) := header t pc + (unit + skip t step pc)
def finalFee (t : Batch) (step pc : ℕ) (body : Kernel) :=
  header t pc + skip t step (donePC body pc)

def cost (t : Batch) (step unit pc : ℕ) (body : Kernel) :=
  t.count * fee t step unit pc + finalFee t step pc body

theorem test (h : AtPC t m step pc left xs s) (loc : Sites P body pc) :
    ∃ z, Local P s z (header t pc) ∧
      AtPC t m step (if 0 < left then pc+2 else pc+1) left xs z := by
  obtain ⟨y,mv,mem,dest⟩ := branch 119 (by decide) h.2.control.remaining
    (Nat.size_le_size h.2.count) h.2.live (target:=pc+2) (by rw [h.1];exact loc.test)
  rw [h.1] at dest
  exact ⟨y,mv,dest,h.2.change mv.live mem⟩

theorem jump (h : AtPC t m step pc left xs s) (loc : P[pc]? = some (.jmpPos 113 dest)) :
    ∃ z, Local P s z (skip t step dest) ∧ AtPC t m step dest left xs z := by
  have pos : 0 < cursor s := (by decide : 0 < 265).trans_le h.2.positive
  rw [← h.1] at loc
  obtain ⟨y,mv,mem,pc⟩ := branch 113 (by decide) h.2.header.free
    (Nat.size_le_size h.2.upper) h.2.live loc
  rw [ite_eq_left pos] at pc
  exact ⟨y,mv,pc,h.2.change mv.live mem⟩

/-- The remaining transition is one actual matrix, mark batch, routing,
peeling, appending and restoration. It begins at the one installed site. -/
def Single (P : Program) (t : Batch) (m : Memory) (step unit pc : ℕ)
    (body : Kernel) (p : PMF (List t.Row)) :=
  ∀ left xs s, AtPC t m step (pc+2) (left+1) xs s →
    Guest.Placed P (pc+2) (body (pc+2)) →
    ∃ μ, Stage P s unit p
      (fun ys z => z.pc = endPC body pc ∧ Turn t step left xs s ys z) μ

theorem visit (loc : Sites P body pc) (single : Single P t m step unit pc body p)
    (h : AtPC t m step pc (left+1) xs s) :
    ∃ μ, Stage P s (fee t step unit pc) p
      (fun ys => AtPC t m step pc left (xs++ys)) μ := by
  obtain ⟨a,run,beginAt⟩ := test h loc
  rw [ite_eq_left (Nat.succ_pos _)] at beginAt
  obtain ⟨ν,one⟩ := single left xs a beginAt loc.visit
  have tail : ∃ μ, Stage P a (unit + skip t step pc) (p.map id)
      (fun ys => AtPC t m step pc left (xs++ys)) μ := by
    refine one.next id ?_
    intro y _ out
    exact jump (pc:=endPC body pc) ⟨out.1,beginAt.2.advance out.2⟩ loc.again
  rw [PMF.map_id] at tail
  obtain ⟨_,finish⟩ := tail
  exact finish.before run

theorem close (loc : Sites P body pc) (h : AtPC t m step pc 0 xs s) :
    ∃ y, Local P s y (finalFee t step pc body) ∧ AtPC t m step (donePC body pc) 0 xs y := by
  obtain ⟨u,tested,next⟩ := test h loc
  rw [ite_eq_right (by decide)] at next
  obtain ⟨y,done,ret⟩ := jump next loc.leave
  exact ⟨y,tested.join done,ret⟩

theorem execute (site : Guest.Placed P pc (code body pc))
    (single : Single P t m step unit pc body p) (entry : AtPC t m step pc t.count [] s) :
    ∃ μ, Stage P s (cost t step unit pc body) ((iidList p t.count).map List.flatten)
      (AtPC t m step (donePC body pc) 0) μ ∧
      μ.map (fun y => AppendRoots.readback t.n y.state.mem) = (iidList p t.count).map List.flatten := by
  have loc := sites site
  obtain ⟨μ,run⟩ := PaidFold.forest P p t.count (fee t step unit pc) (finalFee t step pc body)
    (AtPC t m step pc) (AtPC t m step (donePC body pc) 0)
    (fun _ _ => close loc) (fun _ _ _ => visit loc single) s entry
  refine ⟨μ,run,?_⟩
  rw [← run.law,PMF.map,PMF.map]
  exact CVPRelease.Flow.bind_on fun y hy => congrArg PMF.pure (run.post y hy).1.2.control.read

#print axioms code
#print axioms test
#print axioms visit
#print axioms execute
end CVPRelease.ForestLoop
