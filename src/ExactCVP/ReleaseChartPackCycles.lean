import ExactCVP.ReleaseChartPackTests

/-! # Empty rank and the change of diagonal across a cycle -/

namespace CVPRelease.ChartPack

open LinftySVP.Algorithm (Memory bits addressBits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open Edge (ExactRun)

variable {d r c : ℕ} {a : Plan d r c} {C : Cache (15*d+r)} {W : Window}
    {s u : Memory}

namespace Tests
open LinftySVP.Algorithm (init)
open EndLeaf.Boundary (host host_at)

def emptyPlan : Plan 0 0 0 := ⟨by decide,258,259,1,2,10,5,by decide,by decide⟩
def emptyCache := GramRebase.cache 7 (fun _ _ => 0 : GramCore.Data 0 (15*0+0)) (fun _ => 0)

theorem empty (old : Memory) (pc : ℕ) (tail : Program) :
    ∃ s, Input emptyPlan emptyCache s ∧
    let z := {init s with pc := pc}
    ∃ y k, Execution emptyPlan emptyCache (host pc text tail) z y k ∧
      y.mem 113 = 259 ∧ y.mem 155 = 259 ∧ y.mem 157 = 259 ∧
      y.mem 212 = 0 ∧ y.mem 213 = 0 ∧ y.mem 158 = 570282959808 ∧
      ∀ j ≤ k, ∀ v ∈ (run (host pc text tail) j z).support, ∀ i ≥ 259, v.mem i = old i := by
  obtain ⟨s,h,_,dirty,_⟩ := realize emptyPlan emptyCache (by decide) old
  refine ⟨s,h,?_⟩
  intro z
  obtain ⟨y,k,e⟩ := placed (z:=z) h rfl (host_at pc text tail)
  have o := e.output
  have mx : (emptyPlan.fields emptyCache).peak 0 = 0 := VarianceRAM.Data.peak_zero _
  refine ⟨y,k,e,o.next,o.base,o.ptr,?_,?_,?_,fun j hj v hv i hi =>
    ((e.prefixFrame j hj v hv).beyond i hi).trans (dirty _ hi)⟩
  · rw [o.scan.prog.peak,mx,Nat.cast_zero]
  · rw [o.cache_scales.2.2.2.2,zero_mul,Nat.cast_zero]
  · rw [o.stride,Plan.stride,mx]
    decide

def turn : Plan 1 1 16 := ⟨by decide,258,563,16,3,1,1,by decide,by decide⟩

/-- After sixteen block visits the first row has been doubled twice,
the last prefix row once, and the suffix row remains unchanged. -/
theorem cycle {m : ℕ} (X : GramCore.Data m (15*1+1)) (t : GramCore.Column m)
    (old : Memory) (pc : ℕ) (tail : Program) :
    let B := GramRebase.cache 7 X t
    ∃ s, Input turn B s ∧ (∀ i ≥ 563, s i = old i) ∧
    let z := {init s with pc := pc}
    ∃ y k, Execution turn B (host pc text tail) z y k ∧
      y.mem 835 = 4 ∧ y.mem 849 = 2 ∧ y.mem 850 = 1 ∧
      y.mem 157 = 851 ∧ y.mem 113 = 883 ∧
      ∀ M : CVP.BinaryFiber.Maps (15*1) 1, WordsAt y.mem 835 (vw fun i =>
        Shear.T M 4 i i) := by
  intro B
  obtain ⟨s,h,_,dirty,_⟩ := realize turn B (by change (0 : ℤ) < 7; decide) old
  refine ⟨s,h,dirty,?_⟩
  intro z
  obtain ⟨y,k,e⟩ := placed (z:=z) h rfl (host_at pc text tail)
  have diag := e.output.scan.input.deltas
  exact ⟨y,k,e,(diag 0).trans (by rfl),(diag 14).trans (by rfl),(diag 15).trans (by rfl),
    e.output.ptr,e.output.next,fun M => e.output.diagonal M⟩

#print axioms empty
#print axioms cycle
end Tests

end CVPRelease.ChartPack
