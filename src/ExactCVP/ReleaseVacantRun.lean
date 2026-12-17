import ExactCVP.ReleaseVacantForest

/-! # Zero child, full original-rank law and actual counter loop -/
namespace CVPRelease.VacantForest
open LinftySVP.Algorithm (Program State)
open ForestArgs (Args)
open ForestLoop (Batch AtPC)
open Spec (Basis)
open FlagImage (Stage)
open GDD.Prob (iidList)
open CVP

def code := ForestLoop.program EmptyTree.code

theorem length (pc : ℕ) : (code pc).length = 1281 := by
  have h := ForestLoop.program_length EmptyTree.code pc
  rw [ForestLoop.donePC,ForestLoop.endPC,EmptyTree.length] at h
  unfold code;omega

variable {x : Args} {P : Program} {s : State} {m : ℕ}

def cost (x : Args) (L pc : ℕ) := ForestLoop.price EmptyTree.code x
  (reserve (Batch.fromArgs x)) (bound (Batch.fromArgs x) L (pc+87+2)) pc

theorem execute (valid : x.Valid) (hi : 265 ≤ x.f) (input : ForestArgs.Input x s.mem)
    (clean : Guest.Clean x.f s.mem) (zero : s.mem 150 = 0) (live : s.halted = false)
    (site : Guest.Placed P s.pc (code s.pc)) :
    let t := Batch.fromArgs x
    ∃ μ, Stage P s (cost x P.length s.pc) ((iidList (law t) x.reps).map List.flatten)
      (AtPC t s.mem (reserve t) (s.pc+1281) 0) μ ∧
      μ.map (fun e => AppendRoots.readback t.n e.state.mem) =
        (iidList (law t) x.reps).map List.flatten := by
  intro t
  rw [← length s.pc]
  exact ForestLoop.launch valid hi input clean live site (single P t s.mem (s.pc+87) zero)

theorem tree (valid : x.Valid) (A : Basis m (15*x.d+x.tail)) (t : Fin m → ℚ) (q : ℚ)
    (idx : x.i = (Projector.step A q x.n).index) :
    let z := Projector.step A q x.n
    let j := Forest.depth A q x.n
    let hk := Nat.le_of_lt_succ z.cut.isLt
    let reader := SeriesRows.prepare A hk t q x.n z.index (j+1) []
    law (Batch.fromArgs x) = SplitPaths.tree j x.a (Regime.pad x.n) reader.read := by
  intro z j hk reader
  let a := args (Batch.fromArgs x) 0 0 0
  have level : a.j = j := by
    change x.j = _
    simp only [j,Args.j,Args.levels,Args.ell,Forest.depth,idx]
  have ar : a.u = Front.arrivals a.n a.d (Regime.pad x.n) := by
    change x.arrivals = Front.arrivals (15*x.d+x.tail) x.d (Regime.pad x.n)
    rw [x.split_eq valid];rfl
  have h := a.trial A hk t q x.n z.index (j+1) x.a (Regime.pad x.n) ar rfl
  dsimp only at h
  rw [SplitPaths.single,level] at h
  exact h

theorem forest (valid : x.Valid) (A : Basis m (15*x.d+x.tail)) (t : Fin m → ℚ) (q : ℚ)
    (idx : x.i = (Projector.step A q x.n).index) (hi : 265 ≤ x.f)
    (input : ForestArgs.Input x s.mem) (clean : Guest.Clean x.f s.mem)
    (zero : s.mem 150 = 0) (live : s.halted = false) (site : Guest.Placed P s.pc (code s.pc)) :
    let batch := Batch.fromArgs x
    let ans := Forest.forest A t q RecPlan.fair x.n x.a x.reps []
    ∃ μ, Stage P s (cost x P.length s.pc) ans
      (AtPC batch s.mem (reserve batch) (s.pc+1281) 0) μ ∧
      μ.map (fun e => AppendRoots.readback batch.n e.state.mem) = ans := by
  have eq := SplitPaths.after_table A t q x.n x.a x.reps []
  dsimp only at eq
  have h := tree valid A t q idx
  dsimp only at h
  intro batch ans
  unfold ans
  rw [eq,← h]
  exact execute valid hi input clean zero live site

#print axioms code
#print axioms length
#print axioms execute
#print axioms tree
#print axioms forest
end CVPRelease.VacantForest
