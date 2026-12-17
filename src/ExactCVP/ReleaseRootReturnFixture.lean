import ExactCVP.ReleaseRootReturnEmpty

/-! # A tight layout, arbitrary dirty low words, and an actual empty batch -/
namespace CVPRelease.RootReturn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Local Stage)
open Spec (Basis Coeff)
open ScoreRAM (clearedX clearedV)
open CVPBase.Distance (denominator)
open ForestLoop (Batch Ready AtPC cursor)
open CVPRelease.Flow (Exit)

namespace Test

def args : ForestArgs.Args := ⟨1,1,0,0,0,0,274,false⟩

noncomputable def sample : Data 0 1 :=
  ⟨0,0,[],258,259,259,259,0,0,1,1,0,1⟩

noncomputable def bank (v : Memory) : Memory :=
  let a := (v.update 140 1).update 141 1
  let b := ((a.update 142 0).update 143 0).update 144 0
  ((b.update 145 0).update 146 274).update 147 0

noncomputable def src (v : Memory) : Memory :=
  let a := ((v.update 113 260).update 160 0).update 161 1
  let b := ((a.update 180 258).update 181 259).update 182 259
  let c := (((b.update 183 259).update 184 0).update 165 0).update 166 0
  let d := ((c.update 171 1).update 172 1).update 185 1
  (d.update 186 0).update 187 1

noncomputable def initial (dirty : Memory) (pc time peak : ℕ) : State :=
  ⟨pc,((bank (src dirty)).filter (fun i => i < 258)).update 259 1,false,time,peak⟩

theorem original (dirty : Memory) (pc time peak : ℕ) :
    Original args sample 260 (initial dirty pc time peak) := by
  have fields : Spec.basisFields sample.A = [0,1] := rfl
  have scale : denominator sample.A sample.t = 1 := by
    simp [sample,denominator]
  have inputs : Inputs sample 260 (initial dirty pc time peak).mem := by
    refine ⟨by decide,by decide,by decide,by decide,by rw [fields]; decide,by decide,by decide,
      by decide,?_,fun i => Fin.elim0 i,fun i => Fin.elim0 i,CorrBatch.Rows.nil _ _,
      by decide,by decide⟩
    rw [fields]
    simp [initial,sample,wordsAt_cons,Finsupp.update_apply]
  refine ⟨⟨inputs,?_,?_,?_,rfl⟩,?_,by unfold ForestArgs.Args.Valid; decide,by decide,rfl,by decide⟩
  · change Spill.snapshot sources (initial dirty pc time peak).mem = sample.words
    rw [Data.words,scale]
    simp [Spill.snapshot,sources,initial,bank,src,Finsupp.update_apply,sample]
  · simp [initial,bank,src,Finsupp.update_apply]
  · intro i hi
    simp [initial,Finsupp.update_apply,show i ≠ 259 by omega,show ¬i < 258 by omega]
  · constructor <;> simp [initial,bank,Finsupp.update_apply,args]

variable {m H : ℕ} {x : ForestArgs.Args} {D : Data m (Batch.fromArgs x).n}
    {P : Program} {s : State}

theorem empty_hot (h : Original x D H s)
    (pl : Guest.Placed P s.pc (forestHot emptyBody s.pc)) :
    ∃ b ν, CVPRelease.Flow.Segment P s b ν ∧
      ν.map (fun y : Exit (List (Batch.fromArgs x).Row) =>
        TrimRAM.readRows (Batch.fromArgs x).n y.state.mem) = PMF.pure [] ∧
      ∀ y ∈ ν.support, y.state.halted = false ∧ y.state.mem 41 = 0 ∧
        y.state.mem 257 = s.mem 257 ∧ Guest.Clean (y.state.mem 248).toNat y.state.mem := by
  obtain ⟨z,μ,ν,_,r,law⟩ := full_hot h pl (fun z _ => emptySingle P _ z.mem _)
  rw [roots,nil_law,PMF.pure_map,D.empty.1] at law
  refine ⟨_,ν,r.segment,law,?_⟩
  intro y hy
  have post := (r.post y hy).1.1
  have val : TrimRAM.readRows (Batch.fromArgs x).n y.state.mem ∈
      (ν.map (fun e => TrimRAM.readRows (Batch.fromArgs x).n e.state.mem)).support :=
    (PMF.mem_support_map_iff ..).mpr ⟨y,hy,rfl⟩
  rw [law,PMF.mem_support_pure_iff,post.read] at val
  exact ⟨post.live,by rw [post.count,val]; rfl,(r.post y hy).1.2.2,post.tail⟩

theorem empty_cold (h : Original x D H s)
    (pl : Guest.Placed P s.pc (forestCold emptyBody s.pc)) :
    ∃ b ν, CVPRelease.Flow.Segment P s b ν ∧
      ν.map (fun y : Exit (Batch.fromArgs x).Row =>
        winner (Batch.fromArgs x).n y.state.mem) = PMF.pure 0 ∧
      ∀ y ∈ ν.support, y.state.halted = false ∧
        Edge.RowAt y.state.mem (y.state.mem 217).toNat (0 : (Batch.fromArgs x).Row) ∧
        y.state.mem 257 = s.mem 257 ∧ Guest.Clean (y.state.mem 225).toNat y.state.mem := by
  obtain ⟨z,μ,ν,_,r,law⟩ := full_cold h pl (fun z _ => emptySingle P _ z.mem _)
  rw [roots,nil_law,PMF.pure_map,D.empty.2] at law
  refine ⟨_,ν,r.segment,law,?_⟩
  intro y hy
  have post := (r.post y hy).1.1
  have val : winner (Batch.fromArgs x).n y.state.mem ∈
      (ν.map (fun e => winner (Batch.fromArgs x).n e.state.mem)).support :=
    (PMF.mem_support_map_iff ..).mpr ⟨y,hy,rfl⟩
  rw [law,PMF.mem_support_pure_iff,post.read] at val
  exact ⟨post.live,val ▸ post.row,(r.post y hy).1.2.2,post.tail⟩

#print axioms original
#print axioms empty_hot
#print axioms empty_cold

end Test
end CVPRelease.RootReturn
