import ExactCVP.ReleaseLeafBatchZero

/-! Two successive, distinct supported tapes through the same reader. -/

namespace CVPRelease.LeafBatch

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open PickRow (Bases)
open EndLeaf (Request FreshLayout FreshInput FreshExecution freshWrites freshText)
open CVPRelease.Flow (Segment Exit)

variable {d r D c : ℕ}
variable {J : Job d r D c} {m u v : Memory} {i j : ℕ} {s z : State} {P : Program}

open LinftySVP.Algorithm (init)
open RationalChart
namespace Boundary
open EndLeaf.Boundary (three host host_at)

def timeout : EndLeaf.Sample three := fun _ => true
def later : EndLeaf.Sample three := fun i => PickRow.Boundary.later i.val

theorem three_valid (k pc : ℕ) : (packed three k 1 2 pc).Valid := by
  have base : three.base.leaf = PickRow.Boundary.test (fun _ => false) :=
    EndLeaf.Boundary.sample_eq (fun _ => false)
  have fields : PickRow.Chart three.base.leaf 1 := by rw [base]; exact PickRow.Boundary.chart _
  have small : three.base.leaf.Small 2 := by rw [base]; exact PickRow.Boundary.small _
  exact ⟨packed_layout ..,by change 0 < Exact.integer 1; decide,
    by change 0 < (1 : ℕ); decide,small,fields⟩

theorem timeout_value : vw (three.reader.read three.M timeout) = [3,-3,1] := by
  obtain ⟨_,_,_,_,_,_,_,e,_,_⟩ := EndLeaf.Boundary.fallback 0 0 0 []
  exact EndLeaf.Boundary.exhausted_read e.reader.result

theorem later_value :
    three.reader.read three.M later 1 = 3 ∧ three.reader.read three.M later 2 = -1 := by
  obtain ⟨_,_,_,_,_,_,e,_,_,_,_,one,two,_⟩ := EndLeaf.Boundary.success 0
  exact ⟨(e.result.all ⟨1,by decide⟩).symm.trans one,(e.result.all ⟨2,by decide⟩).symm.trans two⟩

theorem two_supported {J : Job 0 3 3 1} (b : J.Layout)
    {τ : PMF (Exit (List (EndLeaf.Sample J.q)))} (a : Coupled J P s τ)
    (t u : EndLeaf.Sample J.q) (two : J.k = 2)
    (first : vw (J.q.reader.read J.q.M t) = [3,-3,1])
    (last : J.q.reader.read J.q.M u 1 = 3 ∧ J.q.reader.read J.q.M u 2 = -1) :
    ∃ x ∈ τ.support, x.value = [t,u] ∧ x.state ∈ (run P x.ticks s).support ∧
      x.state.mem J.dst = 3 ∧ x.state.mem (J.dst+1) = -3 ∧ x.state.mem (J.dst+2) = 1 ∧
      x.state.mem (J.dst+4) = 3 ∧ x.state.mem (J.dst+5) = -1 ∧
      x.state.mem 219 = ((J.dst+6 : ℕ) : ℤ) ∧ x.state.pc = J.pc+576 ∧
      ∃ y, run P 42 y = PMF.pure x.state ∧
        ∀ v ∈ (run P 34 y).support,
          Chunks.indirect v.mem P[v.pc]? = some (.read (J.dst+5) (-1)) := by
  obtain ⟨x,hx,val⟩ := a.realize [t,u] two.symm
  have e := a.complete b hx
  have image : (project J.q x).value = [J.q.reader.read J.q.M t,J.q.reader.read J.q.M u] := by
    change List.map _ x.value = _
    rw [val]
    rfl
  let w := J.q.reader.read J.q.M u
  have words : WordsAt x.state.mem J.dst ([3,-3,1] ++ vw w) := by
    have h := e.data.words_zero
    rw [image,List.flatMap_cons,first,List.flatMap_cons,List.flatMap_nil,List.append_nil] at h
    exact h
  obtain ⟨left,right⟩ := ReverseRAM.array_append.mp words
  have cells := CenterRAM.coord_fields.mp right
  have cursor : x.state.mem 219 = (J.stop : ℤ) := e.cursor.1
  rw [Job.stop,Job.ptr,two] at cursor
  refine ⟨x,hx,val,a.segment.physical _ hx,wordsAt_get left 0 (by decide),
    wordsAt_get left 1 (by decide),wordsAt_get left 2 (by decide),
    (cells 1).trans last.1,(cells 2).trans last.2,cursor,e.pc,?_⟩
  obtain ⟨y,_,_,_,scan,_,_⟩ := e.path
  have run := scan.paid.returned
  rw [two] at run
  have visits := scan.log
  rw [image,List.flatMap_cons,first,List.flatMap_cons,List.flatMap_nil,List.append_nil] at visits
  have log : Chunks.Follows P y.state (scanLog J.dst ([3,-3,1] ++ vw w)) := visits
  let l : Fin ([3,-3,1] ++ vw w).length := ⟨5,by simp [vw]⟩
  have word : ([3,-3,1] ++ vw w).get l = -1 := by
    change (vw w)[2]'(by simp [vw]) = -1
    simpa [vw,w] using last.2
  refine ⟨y.state,run,?_⟩
  have fetch := load_at log l
  rw [word] at fetch
  exact fetch

/-- Relocation, nonzero initial clock, arbitrary prior high payload and
arbitrary trailing caller. Both choices have positive joint probability. -/
theorem signed_pair (old : Memory) (clock peak : ℕ) (tail : Program) :
    let J := packed three 2 1 2 37
    let P := host 37 fullText tail
    ∃ m, J.Input m ∧
      (∀ l : Fin three.reader.count, m (J.a.src+l.val) = old (J.a.src+l.val)) ∧
      (∀ l : Fin 3, m (J.a.vec+l.val) = old (J.a.vec+l.val)) ∧
      (∀ l, J.dst ≤ l → m l = old l) ∧
      let s := {init m with pc := 37, time := clock, peak := peak}
      ∃ τ, Coupled J P s τ ∧ ∃ x ∈ τ.support, x.value = [timeout,later] ∧
        x.state ∈ (run P x.ticks s).support ∧
        x.state.mem J.dst = 3 ∧ x.state.mem (J.dst+1) = -3 ∧ x.state.mem (J.dst+2) = 1 ∧
        x.state.mem (J.dst+4) = 3 ∧ x.state.mem (J.dst+5) = -1 ∧
        x.state.mem 219 = ((J.dst+6 : ℕ) : ℤ) ∧ x.state.pc = 613 ∧
        ∃ y, run P 42 y = PMF.pure x.state ∧
          ∀ v ∈ (run P 34 y).support,
            Chunks.indirect v.mem P[v.pc]? = some (.read (J.dst+5) (-1)) := by
  intro J P
  obtain ⟨m,h,tape,tmp,out⟩ := packed_input three 2 1 2 37 old
  refine ⟨m,h,tape,tmp,out,?_⟩
  intro s
  have b : J.Valid := three_valid 2 37
  obtain ⟨τ,a⟩ := coupled (s := s) b h rfl rfl (host_at 37 fullText tail)
  exact ⟨τ,a,two_supported b.layout a timeout later rfl timeout_value later_value⟩

#print axioms timeout_value
#print axioms later_value
#print axioms two_supported
#print axioms signed_pair
end Boundary

end CVPRelease.LeafBatch
