import ExactCVP.ReleaseLayerHandoff

/-!
# Original-rank forest starting with the actual child table and integer cache

The only child descriptor supplied is its count and row base. The worker
constructs all weights, normalizes all variances and calls the full tree
loop with its output reservation strictly after the shared arrays.
-/
namespace CVPRelease.LayerTables
open LinftySVP.Algorithm (Program State Memory)
open ForestArgs (Args)
open ForestLoop (Batch Ready)
open GramCore (Data Column)
open GramRebase (cache Represents)
open Spec (Basis Coeff)
open PickScan (Fraction)
open FlagImage (Local Stage)
open WeightFrame (frontier)
open CVP

def prefixCode (pc : ℕ) := program pc ++ exit (pc+758)
def original (pc : ℕ) := prefixCode pc ++ ForestSwitch.program true (pc+760)

theorem prefix_length (pc : ℕ) : (prefixCode pc).length = 760 := by
  rw [prefixCode,List.length_append,length,exit_length]

theorem original_length (pc : ℕ) : (original pc).length = 4078 := by
  rw [original,List.length_append,prefix_length,ForestSwitch.length];rfl

variable {m k G g ch : ℕ} {x : Args} {p : Fraction} {Q : ℚ} {P : Program}
    {s v u z : State} {X : Data m (15*x.d+x.tail)} {y : Column m} {D : ℤ}
    {xs : List (Coeff (15*x.d+x.tail-k))}
    {A : Basis m (15*x.d+x.tail)} {t : Fin m → ℚ}
    {h : Context x p G xs.length m k}

def prefixFee (x : Args) (p : Fraction) (X : Data m (15*x.d+x.tail)) (y : Column m) (D : ℤ)
    (g ch k G : ℕ) (xs : List (Coeff (15*x.d+x.tail-k))) (h : Context x p G xs.length m k) (pc : ℕ) :=
  let a := plan x p G xs.length m k h
  LayerWeight.cost x X y D g ch k xs p pc +
    charge a (cache D X y) (pc+523) + Transfers.price bump a.next.size

theorem prefix_run (h : Context x p G xs.length m k) (entry : LayerScale.Feed x X y D g ch k xs p s)
    (addr : s.mem 184 = (G:ℤ)) (cells : CacheRAM.Materialized G (cache D X y) s.mem)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q) (site : Guest.Placed P s.pc (prefixCode s.pc)) :
    ∃ z, Local P s z (prefixFee x p X y D g ch k G xs h s.pc) ∧
      z.pc = s.pc+760 ∧ Handoff x X y D k G xs p Q h s z := by
  unfold prefixCode at site
  obtain ⟨v,run,pc,built⟩ := execute h entry addr cells rep full pos eq (Compile.placed_left site)
  have tail := Compile.placed_right site
  rw [length,← pc] at tail
  obtain ⟨z,mv,atPC,give⟩ := deliver built entry.input run.live tail
  exact ⟨z,run.join mv,by rw [atPC,pc],give⟩

abbrev cut (x : Args) (A : Basis m (15*x.d+x.tail)) (Q : ℚ) := (Projector.step A Q x.n).cut.val

variable {child : ForestSwitch.Children x A Q}

theorem Handoff.ready (h : Context x p G child.length m (cut x A Q))
    (out : Handoff x X y D (cut x A Q) G child p Q h s z)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (canonical : cache D X y = LevelReuse.prepare A t) (valid : x.Valid)
    (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q)
    (idx : x.i = (Projector.step A Q x.n).index) (ne : 0 < child.length) :
    let a := plan x p G child.length m (cut x A Q) h
    let b := ports x p G child.length m (cut x A Q) h
    let arg := reposition x a.next
    FreshForest.Shared true (Batch.fromArgs arg) b (FreshForest.reader arg A t Q child ne) z.mem := by
  intro a b arg
  have chart := out.shared rep full canonical valid pos eq ne
  have j : x.j = Forest.depth A Q x.n := by
    simp only [Args.j,Args.levels,Args.ell,Forest.depth,idx]
  change FreshForest.Shared true (Batch.fromArgs arg) b
    (TreeHead.reader A h.cut t Q x.n x.i x.j child ne) z.mem at chart
  rw [j,idx] at chart
  exact chart

theorem build (h : Context x p G child.length m (cut x A Q))
    (entry : LayerScale.Feed x X y D g ch (cut x A Q) child p s)
    (addr : s.mem 184 = (G:ℤ)) (cells : CacheRAM.Materialized G (cache D X y) s.mem)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (canonical : cache D X y = LevelReuse.prepare A t)
    (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q)
    (idx : x.i = (Projector.step A Q x.n).index) (site : Guest.Placed P s.pc (original s.pc)) :
    let k := cut x A Q
    let a := plan x p G child.length m k h
    let b := ports x p G child.length m k h
    let arg := reposition x a.next
    let cost := prefixFee x p X y D g ch k G child h s.pc +
      ForestSwitch.price arg A t Q child true b P.length (s.pc+760)
    let ans := Forest.forest A t Q RecPlan.fair x.n x.a x.reps child
    ∃ μ, Stage P s cost ans
      (fun rows u => u.pc = s.pc+4078 ∧
        ∃ z, Handoff x X y D k G child p Q h s z ∧
          Ready (Batch.fromArgs arg) z.mem (ForestSwitch.step arg A t Q child) 0 rows u) μ ∧
      μ.map (fun e => AppendRoots.readback (15*x.d+x.tail) e.state.mem) = ans := by
  intro k a b arg cost ans
  unfold original at site
  obtain ⟨z,pre,pc,linked⟩ := prefix_run h entry addr cells rep full pos eq (Compile.placed_left site)
  have call := Compile.placed_right site
  rw [prefix_length,← pc] at call
  have claim := linked.ready h rep full canonical entry.valid pos eq idx
  have hi : 265 ≤ a.next := h.high.trans ((Nat.le_add_right ..).trans a.front_le)
  obtain ⟨ν,trees,_⟩ := ForestSwitch.execute (x:=arg) (A:=A) (t:=t) (Q:=Q)
    entry.valid idx child hi linked.input linked.clean linked.fixed.1 claim pre.live call
  rw [pc] at trees
  obtain ⟨μ,run⟩ := trees.before pre
  have done : ForestSwitch.exitPC true (s.pc+760) = s.pc+4078 := by
    rw [ForestSwitch.end_eq,ForestSwitch.length];rfl
  have result : ∀ y ∈ μ.support, y.state.pc = s.pc+4078 ∧
      Ready (Batch.fromArgs arg) z.mem (ForestSwitch.step arg A t Q child) 0 y.value y.state :=
    fun y hy => ⟨(run.post y hy).1.1.trans done,(run.post y hy).1.2⟩
  refine ⟨μ,⟨run.segment,run.law,?_⟩,?_⟩
  · intro y hy
    exact ⟨⟨(result y hy).1,z,linked,(result y hy).2⟩,(run.post y hy).2⟩
  · refine Eq.trans ?_ run.law
    exact CVPRelease.Repeat.map_on fun y hy => (result y hy).2.control.read

#print axioms original
#print axioms original_length
#print axioms prefix_run
#print axioms Handoff.ready
#print axioms build
end CVPRelease.LayerTables
