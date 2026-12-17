import ExactCVP.ReleaseFreshSingle

/-! # Nonempty-child execution over the whole forest -/
namespace CVPRelease.FreshForest
open LinftySVP.Algorithm (Program State)
open ForestLoop (Batch AtPC)
open ForestArgs (Args)
open EndLeaf (Request)
open FlagImage (Stage)
open Spec (Basis)
open GDD.Prob (iidList)
open CVP

def program (mode : Bool) := ForestLoop.program (code mode)

theorem program_length (mode : Bool) (pc : ℕ) :
    (program mode pc).length = offset mode + 1762 := by
  have eq := ForestLoop.program_length (code mode) pc
  rw [ForestLoop.donePC,ForestLoop.endPC,length] at eq
  unfold program;omega

variable {m c : ℕ} {x : Args} {mode : Bool} {s : State} {P : Program} {b : Ports}

noncomputable def cost (mode : Bool) (x : Args) (b : Ports)
    (q : Request x.d x.tail m c) (pc : ℕ) :=
  let t := Batch.fromArgs x
  ForestLoop.price (code mode) x (reserve t q) (bound mode t q b (pc+87+2)) pc

theorem run {q : Request x.d x.tail m c}
    (valid : x.Valid) (hi : 265 ≤ x.f) (input : ForestArgs.Input x s.mem)
    (clean : Guest.Clean x.f s.mem) (shared : Shared mode (Batch.fromArgs x) b q s.mem)
    (live : s.halted = false) (site : Guest.Placed P s.pc (program mode s.pc)) :
    let t := Batch.fromArgs x
    ∃ μ, Stage P s (cost mode x b q s.pc) ((iidList (law t q) x.reps).map List.flatten)
      (AtPC t s.mem (reserve t q) (s.pc+(program mode s.pc).length) 0) μ ∧
      μ.map (fun e => AppendRoots.readback t.n e.state.mem) =
        (iidList (law t q) x.reps).map List.flatten :=
  ForestLoop.launch valid hi input clean live site (single shared P (s.pc+87))

def reader (x : Args) (A : Basis m (15*x.d+x.tail)) (t : Fin m → ℚ) (Q : ℚ)
    (xs : List (Spec.Coeff (15*x.d+x.tail-(Projector.step A Q x.n).cut.val)))
    (pos : 0 < xs.length) :=
  TreeHead.reader A (Nat.le_of_lt_succ (Projector.step A Q x.n).cut.isLt)
    t Q x.n (Projector.step A Q x.n).index (Forest.depth A Q x.n) xs pos

theorem tree (valid : x.Valid) (A : Basis m (15*x.d+x.tail)) (t : Fin m → ℚ) (Q : ℚ)
    (xs : List (Spec.Coeff (15*x.d+x.tail-(Projector.step A Q x.n).cut.val)))
    (pos : 0 < xs.length) (idx : x.i = (Projector.step A Q x.n).index) :
    let z := Projector.step A Q x.n
    let j := Forest.depth A Q x.n
    let hk := Nat.le_of_lt_succ z.cut.isLt
    let plan := SeriesRows.prepare A hk t Q x.n z.index (j+1) xs
    law (Batch.fromArgs x) (reader x A t Q xs pos) =
      SplitPaths.tree j x.a (Regime.pad x.n) plan.read := by
  intro z j hk plan
  have h : x.j = j := by simp only [j,Args.j,Args.levels,Args.ell,Forest.depth,idx]
  have a : x.arrivals = Front.arrivals (15*x.d+x.tail) x.d (Regime.pad x.n) := by
    rw [x.split_eq valid];rfl
  unfold law given
  simp only [Batch.fromArgs,h,a]
  rfl

theorem forest (valid : x.Valid) (A : Basis m (15*x.d+x.tail)) (t : Fin m → ℚ) (Q : ℚ)
    (xs : List (Spec.Coeff (15*x.d+x.tail-(Projector.step A Q x.n).cut.val)))
    (pos : 0 < xs.length) (idx : x.i = (Projector.step A Q x.n).index)
    (hi : 265 ≤ x.f) (input : ForestArgs.Input x s.mem) (clean : Guest.Clean x.f s.mem)
    (shared : Shared mode (Batch.fromArgs x) b (reader x A t Q xs pos) s.mem)
    (live : s.halted = false) (site : Guest.Placed P s.pc (program mode s.pc)) :
    let batch := Batch.fromArgs x
    let q := reader x A t Q xs pos
    let ans := Forest.forest A t Q RecPlan.fair x.n x.a x.reps xs
    ∃ μ, Stage P s (cost mode x b q s.pc) ans
      (AtPC batch s.mem (reserve batch q) (s.pc+(program mode s.pc).length) 0) μ ∧
      μ.map (fun e => AppendRoots.readback batch.n e.state.mem) = ans := by
  have eq := SplitPaths.after_table A t Q x.n x.a x.reps xs
  dsimp only at eq
  have h := tree valid A t Q xs pos idx
  dsimp only at h
  intro batch q ans
  unfold ans
  rw [eq,← h]
  exact run valid hi input clean shared live site

#print axioms program
#print axioms program_length
#print axioms tree
#print axioms run
#print axioms forest
end CVPRelease.FreshForest
