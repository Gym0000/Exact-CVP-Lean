import ExactCVP.ReleaseDirectPickTests

/-! # Cold test starting before correction with a signed singleton -/

namespace CVPRelease.DirectPick

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_length fragment_seq)
open RSA.Machine.Primitives (coinFree)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Edge (Fits TableAt RowAt ExactRun)
open ScoreRAM (clearedX clearedV)
open FlagImage (Local)
open CorrSpace (Plan)
open ListFuel (actual)

namespace Test

def plan : Plan := ⟨268,268,268,999,267,268⟩
def root : Coeff 1 := ![-3]
noncomputable def base : Basis 0 1 := 0

/-- The cap in the plan is ignored. Even the old instance bank and the
incoming value of the computed cap register are arbitrary. -/
noncomputable def rawMemory (s : Memory) : Memory :=
  let f := s.filter (fun i => i < 265)
  let g := (((f.update 120 0).update 121 1).update 122 268).update 123 268
  let h := (((g.update 124 268).update 125 0).update 127 267).update 128 1
  let k := (((h.update 129 268).update 130 265).update 131 0).update 132 1
  let l := (((k.update 133 1).update 136 0).update 137 1).update 138 0
  (((l.update 139 1).update 266 1).update 267 (-3)).filter (fun i => i < 268)

noncomputable def initial (s : Memory) (time peak : ℕ) : State :=
  ⟨0,rawMemory s,false,time,peak⟩

theorem raw_start (s : Memory) (time peak : ℕ) :
    ListFuel.Start plan base 0 [] [root] 265 0 0 1 1 0 1 (initial s time peak) := by
  have fields : Spec.basisFields base = [0,1] := rfl
  refine ⟨⟨⟨?_,?_,?_⟩,?_,?_,?_⟩,by decide,?_,by decide,⟨?_,?_,?_,?_⟩,by decide,?_,
    by constructor <;> decide,by decide,by decide,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    CorrBatch.Rows.nil _ _,?_,?_,rfl⟩
  · simp [initial,rawMemory,Finsupp.update_apply]
  · simp [initial,rawMemory,Finsupp.update_apply]
  · simp [initial,rawMemory,Finsupp.update_apply]
  · simp [initial,rawMemory,Finsupp.update_apply]
  · simp [initial,rawMemory,Finsupp.update_apply]
  · simp [initial,rawMemory,Finsupp.update_apply]
  · rw [fields]
    simp [initial,rawMemory,Finsupp.update_apply,wordsAt_cons]
  · simp [initial,rawMemory,Finsupp.update_apply]
  · simp [initial,rawMemory,Finsupp.update_apply,CVPBase.Distance.denominator]
  · simp [initial,rawMemory,Finsupp.update_apply]
  · simp [initial,rawMemory,Finsupp.update_apply]
  · simp [plan,initial,rawMemory,Finsupp.update_apply]
  · intro i x eq j
    cases i with
    | zero =>
      have e : root = x := Option.some.inj eq
      subst x
      fin_cases j
      simp [root,plan,initial,rawMemory,Finsupp.update_apply]
    | succ i => simp at eq
  · intro i hi
    change 268 ≤ i at hi
    simp [initial,rawMemory,Nat.not_lt.mpr hi]

theorem single_out : output base 0 [] [root] 0 0 1 1 0 1 = [root] := by
  rw [output,← CleanList.program_eq]
  change CleanList.checked 0 0 (CleanList.trim base 0 ((↑(0:ℤ):ℚ)/↑(1:ℤ)) [root]) = [root]
  have cut : CleanList.trim base 0 0 [root] = [root] := by
    simp [CleanList.trim,Tiny.pick_cons,RationalChart.Exact.add_eq,Tiny.score_eq]
    exact le_rfl
  rw [Int.cast_zero,zero_div,cut]
  rfl

theorem location : returned plan base 0 [] [root] 0 0 1 1 0 1 = ⟨295,268,268,296⟩ := by
  rfl

theorem cold_single (s : Memory) (time peak : ℕ) (rest : Program) :
    let H := cold 0 ++ rest
    let a := initial s time peak
    ∃ j v z, run H j a = PMF.pure v ∧ v.pc = 790 ∧ v.mem 41 = 1 ∧ v.mem 218 = 295 ∧
      v.mem 248 = 296 ∧ TrimRAM.readRows 1 v.mem = [root] ∧
      run H (j+5+ticks 1 0 1) a = PMF.pure z ∧ z.pc = 940 ∧ z.halted = false ∧
      z.mem 215 = 1 ∧ z.mem 217 = 299 ∧ z.mem 225 = 300 ∧ z.mem 299 = -3 ∧
      z.mem 267 = -3 ∧ z.mem 257 = s 257 ∧ Guest.Clean 300 z.mem := by
  intro H a
  have loc : At H a.pc (cold a.pc) := (At.self H).left
  obtain ⟨v,e,z,r,_,pc⟩ := cold_execute (raw_start s time peak) loc
  rw [location,single_out] at r
  obtain ⟨j,_,listRun,_,pickRun⟩ := r.path
  have result := r.pick.result
  have ans := result.answer
  rw [result.winner,Int.toNat_natCast] at ans
  refine ⟨j,v,z,listRun,r.listPC,r.returnedList.count,r.returnedList.source,
    r.returnedList.free,r.returnedList.decoded,pickRun,pc,r.pick.paid.live,result.count,
    result.winner,result.next,ans 0,?_,?_,r.pick.frame.tail⟩
  · rw [r.preserved.2.2.1 267 (by decide) (by decide)]
    simp [initial,rawMemory,Finsupp.update_apply]
  · rw [r.preserved.2.1]
    simp [initial,rawMemory,Finsupp.update_apply]

#print axioms raw_start
#print axioms single_out
#print axioms cold_single

end Test
end CVPRelease.DirectPick
