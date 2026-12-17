import ExactCVP.ReleaseVacantRun
import ExactCVP.ReleaseFreshRun

/-! # Dispatch on the actual child count and repeat the selected tree kernel -/
namespace CVPRelease.ForestSwitch
open LinftySVP.Algorithm (Program State Memory)
open ForestLoop (Batch AtPC)
open ForestArgs (Args)
open FreshForest (Ports reader)
open FlagImage (Local Stage)
open Spec (Basis Coeff)
open SmallDispatch (branch branchFee)
open CVP

def start (pc : ℕ) := pc+1283
def exitPC (mode : Bool) (pc : ℕ) :=
  start pc + (FreshForest.program mode (start pc)).length

def body (mode : Bool) (pc : ℕ) :=
  VacantForest.code (pc+1) ++
    ([.jmpPos 113 (exitPC mode pc)] ++ FreshForest.program mode (start pc))

def program (mode : Bool) (pc : ℕ) : Program :=
  [.jmpPos 150 (start pc)] ++ body mode pc

theorem length (mode : Bool) (pc : ℕ) :
    (program mode pc).length = if mode then 3318 else 3175 := by
  simp only [program,List.length_append,body,VacantForest.length,FreshForest.program_length,
    List.length_singleton]
  cases mode <;> rfl

theorem end_eq (mode : Bool) (pc : ℕ) :
    exitPC mode pc = pc + (program mode pc).length := by
  simp only [exitPC,program,List.length_append,body,VacantForest.length,
    List.length_singleton,start];omega

structure Sites (P : Program) (mode : Bool) (pc : ℕ) : Prop where
  test : P[pc]? = some (.jmpPos 150 (start pc))
  zero : Guest.Placed P (pc+1) (VacantForest.code (pc+1))
  skip : P[pc+1+1281]? = some (.jmpPos 113 (exitPC mode pc))
  full : Guest.Placed P (start pc) (FreshForest.program mode (start pc))

variable {m : ℕ} {x : Args} {mode : Bool} {s z : State} {P : Program} {b : Ports}
  {A : Basis m (15*x.d+x.tail)} {t : Fin m → ℚ} {Q : ℚ}

theorem sites (pl : Guest.Placed P s.pc (program mode s.pc)) : Sites P mode s.pc := by
  unfold program body at pl
  have head := Compile.placed_left pl
  have rest := Compile.placed_right pl
  rw [List.length_singleton] at rest
  have tail := Compile.placed_right rest
  rw [VacantForest.length] at tail
  exact ⟨head 0 (by simp),Compile.placed_left rest,Compile.placed_left tail 0 (by simp),
    Compile.placed_right tail⟩

abbrev Children (x : Args) (A : Basis m (15*x.d+x.tail)) (Q : ℚ) :=
  List (Coeff (15*x.d+x.tail-(Projector.step A Q x.n).cut.val))

def step (x : Args) (A : Basis m (15*x.d+x.tail)) (t : Fin m → ℚ)
    (Q : ℚ) (xs : Children x A Q) :=
  let u := Batch.fromArgs x
  if h : 0 < xs.length then FreshForest.reserve u (reader x A t Q xs h)
  else VacantForest.reserve u

def skipCost (x : Args) (mode : Bool) (pc : ℕ) :=
  let u := Batch.fromArgs x
  branchFee (exitPC mode pc) (u.last (VacantForest.reserve u)).size

noncomputable def price (x : Args) (A : Basis m (15*x.d+x.tail)) (t : Fin m → ℚ)
    (Q : ℚ) (xs : Children x A Q) (mode : Bool) (b : Ports) (L pc : ℕ) :=
  branchFee (start pc) xs.length.size +
    if h : 0 < xs.length then FreshForest.cost mode x b (reader x A t Q xs h) (start pc)
    else VacantForest.cost x L (pc+1) + skipCost x mode pc

theorem vacant (valid : x.Valid) (idx : x.i = (Projector.step A Q x.n).index)
    (hi : 265 ≤ x.f) (input : ForestArgs.Input x s.mem)
    (clean : Guest.Clean x.f s.mem) (zero : s.mem 150 = 0)
    (pl : Sites P mode s.pc) (mem : z.mem = s.mem) (pc : z.pc = s.pc+1)
    (live : z.halted = false) :
    let u := Batch.fromArgs x
    ∃ μ, Stage P z (VacantForest.cost x P.length (s.pc+1) + skipCost x mode s.pc)
      (Forest.forest A t Q RecPlan.fair x.n x.a x.reps [])
      (AtPC u s.mem (VacantForest.reserve u) (exitPC mode s.pc) 0) μ := by
  intro u
  obtain ⟨μ,call,_⟩ := VacantForest.forest (s:=z) valid A t Q idx hi (by rwa [mem])
    (by rwa [mem]) (by rw [mem,zero]) live (P:=P) (by rw [pc];exact pl.zero)
  rw [pc,mem] at call
  obtain ⟨ν,last⟩ := call.next (c:=skipCost x mode s.pc) id
    (after:=AtPC u s.mem (VacantForest.reserve u) (exitPC mode s.pc) 0)
    (fun _ _ h => ForestLoop.jump h pl.skip)
  erw [PMF.map_id] at last
  exact ⟨ν,last⟩

theorem execute (valid : x.Valid) (idx : x.i = (Projector.step A Q x.n).index)
    (xs : Children x A Q) (hi : 265 ≤ x.f) (input : ForestArgs.Input x s.mem)
    (clean : Guest.Clean x.f s.mem) (count : s.mem 150 = (xs.length:ℤ))
    (table : ∀ h : 0 < xs.length,
      FreshForest.Shared mode (Batch.fromArgs x) b (reader x A t Q xs h) s.mem)
    (live : s.halted = false) (site : Guest.Placed P s.pc (program mode s.pc)) :
    let u := Batch.fromArgs x
    let ans := Forest.forest A t Q RecPlan.fair x.n x.a x.reps xs
    ∃ μ, Stage P s (price x A t Q xs mode b P.length s.pc) ans
      (AtPC u s.mem (step x A t Q xs) (exitPC mode s.pc) 0) μ ∧
      μ.map (fun y => AppendRoots.readback u.n y.state.mem) = ans := by
  intro u ans
  have pl := sites site
  obtain ⟨z,test,mem,pc⟩ := branch 150 (by decide) count le_rfl live pl.test
  have bodyRun : ∃ μ, Stage P s (price x A t Q xs mode b P.length s.pc) ans
      (AtPC u s.mem (step x A t Q xs) (exitPC mode s.pc) 0) μ := by
    rw [price,step]
    by_cases pos : 0 < xs.length
    · rw [ite_eq_left pos] at pc
      rw [dite_eq_left pos,dite_eq_left pos]
      obtain ⟨_,call,_⟩ := FreshForest.forest (s:=z) valid A t Q xs pos idx hi (by rwa [mem])
        (by rwa [mem]) (b:=b) (mode:=mode) (by rw [mem];exact table pos)
        test.live (P:=P) (by rw [pc];exact pl.full)
      rw [pc,mem] at call
      exact call.before test
    · rw [ite_eq_right pos] at pc
      rw [dite_eq_right pos,dite_eq_right pos]
      have eq : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (not_lt.mp pos))
      have zero : s.mem 150 = 0 := by rw [count,eq]; rfl
      obtain ⟨ν,call⟩ := vacant (t:=t) valid idx hi input clean zero pl mem pc test.live
      unfold ans
      rw [eq] at test ⊢
      exact call.before test
  obtain ⟨μ,run⟩ := bodyRun
  refine ⟨μ,run,?_⟩
  rw [← run.law,PMF.map,PMF.map]
  exact CVPRelease.Flow.bind_on fun y hy => congrArg PMF.pure (run.post y hy).1.2.control.read

#print axioms program
#print axioms length
#print axioms vacant
#print axioms execute
end CVPRelease.ForestSwitch
