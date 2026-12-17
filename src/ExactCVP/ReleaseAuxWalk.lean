import ExactCVP.ReleaseAuxReady

/-! # Full auxiliary forest and selection, including empty children

The clock uses the largest signed data width over the finite support
of this call. This is a proof bound. The program reads the rows it
actually produced and never computes this maximum.
-/
namespace CVPRelease.AuxWalk
open LinftySVP.Algorithm (Program State Memory)
open Spec (Basis Coeff)
open FreshForest (Ports reader)
open ForestArgs (Args)
open ForestLoop (Batch)
open ForestSwitch (Children)
open FlagImage (Stage)
open AuxFinish (Problem Linked Done)
open CVPRelease.Flow (Exit)
open CVP

def program (pc : ℕ) :=
  ForestSwitch.program false pc ++ AuxFinish.program (pc+3175)

theorem length (pc : ℕ) : (program pc).length = 3660 := by
  rw [program,List.length_append,ForestSwitch.length,AuxFinish.program_length];rfl

variable {m : ℕ} {x : Args} {A : Basis m (15*x.d+x.tail)} {t : Fin m → ℚ}
    {Q : ℚ} {xs : Children x A Q} {s : State} {P : Program} {b : Ports}
    {D : Problem m (15*x.d+x.tail)}

noncomputable def raw (x : Args) (A : Basis m (15*x.d+x.tail))
    (t : Fin m → ℚ) (Q : ℚ) (xs : Children x A Q) :=
  Forest.forest A t Q RecPlan.fair x.n x.a x.reps xs

theorem finite (x : Args) (A : Basis m (15*x.d+x.tail)) (t : Fin m → ℚ)
    (Q : ℚ) (xs : Children x A Q) : (raw x A t Q xs).support.Finite := by
  rw [raw,Forest.forest_law,PMF.support_map]
  exact (Set.toFinite _).image _

noncomputable def width (x : Args) (A : Basis m (15*x.d+x.tail)) (t : Fin m → ℚ)
    (Q : ℚ) (xs : Children x A Q) (D : Problem m (15*x.d+x.tail)) :=
  (finite x A t Q xs).toFinset.sup D.width

theorem width_le {W : ℕ}
    (bound : ∀ rs ∈ (raw x A t Q xs).support, ∀ r ∈ rs, ∀ j, (r j).natAbs.size ≤ W) :
    width x A t Q xs D ≤ AuxFinish.commonWidth D W := by
  apply Finset.sup_le
  intro rs hrs
  exact AuxFinish.width_of_roots D (bound _ ((finite ..).mem_toFinset.mp hrs))

noncomputable def price (x : Args) (A : Basis m (15*x.d+x.tail)) (t : Fin m → ℚ)
    (Q : ℚ) (xs : Children x A Q) (D : Problem m (15*x.d+x.tail)) (b : Ports) (L pc : ℕ) :=
  ForestSwitch.price x A t Q xs false b L pc +
  AuxFinish.completionCost (Batch.fromArgs x) (ForestSwitch.step x A t Q xs)
    (pc+3175) m (width x A t Q xs D)

theorem execute (valid : x.Valid) (idx : x.i = (Projector.step A Q x.n).index)
    (hi : 265 ≤ x.f) (input : ForestArgs.Input x s.mem)
    (clean : Guest.Clean x.f s.mem) (count : s.mem 150 = (xs.length:ℤ))
    (table : ∀ h : 0 < xs.length,
      FreshForest.Shared false (Batch.fromArgs x) b (reader x A t Q xs h) s.mem)
    (saved : D.Saved (x.f-8) s.mem)
    (live : s.halted = false) (site : Guest.Placed P s.pc (program s.pc)) :
    let batch := Batch.fromArgs x
    let inc := ForestSwitch.step x A t Q xs
    let ans := raw x A t Q xs
    ∃ μ, Stage P s (price x A t Q xs D b P.length s.pc) (ans.map D.select)
      (Done batch D s.mem inc (s.pc+3660)) μ ∧
      μ.map (AuxFinish.readPair batch.n) = ans.map (fun rs => (rs,D.select rs)) := by
  intro batch inc ans
  unfold program at site
  obtain ⟨ν,forest,_⟩ := ForestSwitch.execute valid idx xs hi input clean count table live
    (Compile.placed_left site)
  have loc : ForestSwitch.exitPC false s.pc = s.pc+3175 := by
    rw [ForestSwitch.end_eq,ForestSwitch.length];rfl
  have suffix := Compile.placed_right site
  rw [show (ForestSwitch.program false s.pc).length = 3175 from ForestSwitch.length ..] at suffix
  rw [loc] at forest
  let C := AuxFinish.completionCost batch inc (s.pc+3175) m (width x A t Q xs D)
  obtain ⟨μ,stage,_,laws⟩ := AuxFinish.continue_stage (C:=C) forest D.select
    (Done batch D s.mem inc (s.pc+3660)) (Linked P batch D) (by
      intro e he ready
      have mem : e.value ∈ ans.support := by
        change e.value ∈ (Forest.forest A t Q RecPlan.fair x.n x.a x.reps xs).support
        rw [← forest.law]
        exact (PMF.mem_support_map_iff ..).mpr ⟨e,he,rfl⟩
      have small : D.width e.value ≤ width x A t Q xs D :=
        Finset.le_sup (f:=D.width) ((finite x A t Q xs).mem_toFinset.mpr mem)
      have put : Guest.Placed P e.state.pc (AuxFinish.program e.state.pc) := by
        rw [ready.1];exact suffix
      obtain ⟨v,z,j,run⟩ := AuxFinish.placed ready.2 saved put
      have paid := run.paid_within ready.2 small
      have ticks := run.ticks_le.trans
        (AuxFinish.clock_mono e.state.pc m batch.n ready.2.upper (AuxFinish.count_le ready.2) small)
      rw [ready.1] at ticks paid
      exact ⟨z,24+j,ticks,run.path.path,paid.time,run.done ready.2 saved ready.1,
        rfl,v,j,rfl,run⟩)
  exact ⟨μ,stage,laws _ _ _ (fun _ _ _ h => Prod.ext h.read.1 h.read.2)⟩

#print axioms program
#print axioms length
#print axioms finite
#print axioms width_le
#print axioms execute
end CVPRelease.AuxWalk
