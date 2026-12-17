import ExactCVP.ReleaseAppendRootsOnline
import ExactCVP.ReleaseAppendRootsTests

/-! # Independent caps, original online records and a zero-trip guard -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.AppendRoots
open CVP.IntegerAveraging
open LayerInit (Source Valid)
open EmitPairs (Trace forward)
open Edge (Log ExactRun loopLog)
open Chunks (Access blockLog indirect)

namespace Tests
open LayerInit.Tests (initial caller seed noRows matrixOnly)
open PeelRAM (answer)
open CVP.PairStream (outputs)

/-- An arbitrarily large quota with a positive stride, no input rows,
and no output space between the base and the occupied matrix. -/
theorem empty_table (B : ℕ) :
    let P := caller combined 11
    let s := initial (install (PeelRAM.Tests.install (seed noRows 0 matrixOnly) B) 0 1) 11
    ∃ w z k, Linked P noRows B 257 1 [] s w z k ∧
      execute P 13 w = PMF.pure z ∧ z.pc = 975 ∧ z.mem 117 = 0 ∧ z.mem 119 = 1 ∧
      z.mem 204 = (B : ℤ) ∧ z.mem 257 = 1 ∧ z.mem 271 = 1 ∧
      (∀ j ≤ 13, ∀ u ∈ (execute P j w).support, ∀ q > 256, u.mem q = w.mem q) ∧
      z.time ≤ w.time + charge 0 16 noRows.table.coeffBits 0 1 (PeelRAM.address noRows B w.pc) := by
  intro P s
  have valid := LayerInit.Tests.noRows_valid
  have e : PeelRAM.Entry noRows B s.mem := install_entry valid
    (PeelRAM.Tests.install_entry valid (LayerInit.Tests.noRows_input 0) B) _ _
  have c : Controller 257 (1+1) ([] : List (Vec noRows.n)) s.mem := by
    apply Controller.empty (by decide) <;> simp [s,initial,install,Finsupp.update_apply]
  have nil : answer noRows B = [] := PeelRAM.empty rfl _
  have reserve : Below noRows (cursor 257 ([]++answer noRows B)) := by
    rw [nil]
    exact Below.of_bases (by decide) (by decide) (by decide) (by decide)
  obtain ⟨w,z,k,r⟩ := link (s := s) valid (by decide) e.input e.total c reserve.room rfl
    (LayerInit.Tests.placed combined 11)
  obtain ⟨go,fr,_⟩ := r.collector.no_words (.inl (by rw [nil]; rfl))
  have out := r.returned.value
  have keep (q : ℕ) (lo : 256 < q) (hi : q < 272) : z.mem q = s.mem q := by
    apply r.high reserve.room le_rfl (by rw [r.returned.span.run]; simp) lo
    rw [nil]
    exact .inr (.inl ⟨lo,hi⟩)
  refine ⟨w,z,k,r,go,r.returned.pc,?_,out.controller.remaining,?_,?_,?_,fr,?_⟩
  · rw [out.copied.stored,nil]; rfl
  · rw [out.unused,nil]; rfl
  · rw [keep 257 (by decide) (by decide)]
    simp [s,initial,install,PeelRAM.Tests.install,Finsupp.update_apply,LayerInit.Tests.high_cell
      (q := 257) (by decide) (by decide),matrixOnly]
  · rw [keep 271 (by decide) (by decide)]
    simp [s,initial,install,PeelRAM.Tests.install,Finsupp.update_apply,LayerInit.Tests.high_cell
      (q := 271) (by decide) (by decide),matrixOnly]
  · have time := r.collector.time
    rw [timeBound,nil] at time
    exact time

def firstRecord (i : Fin first.u) : RouteLayer.Item first.N first.n :=
  ⟨(⟨0,by decide⟩, decide (3 ≤ i.val)),[],first.X i⟩

noncomputable def observations : List (List (Vec 1)) :=
  [(outputs (RouteKey.rowRules first.M (Shear.order first.d first.m))
    (List.ofFn firstRecord)).take 7,PeelRAM.Tests.online]

theorem online_records : List.Forall₂ Forest.Online trees observations := by
  have one : PeelRAM.rows first = (List.ofFn firstRecord).map RouteLayer.pack := by
    rw [PeelRAM.rows,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    change Fin 5 at i
    fin_cases i <;> rfl
  have two : PeelRAM.rows second = (List.ofFn PeelRAM.Tests.original).map RouteLayer.pack := by
    rw [PeelRAM.rows,List.map_ofFn]
    exact congrArg List.ofFn (funext PeelRAM.Tests.packed)
  refine .cons (.records (a := first) (B := 7) _ one ?_)
    (.cons (.records (a := second) (B := 3) _ two ?_) .nil)
  all_goals
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    rfl

theorem online_run :
    let P := caller Forest.loop 43
    let s := initial memory 43
    ∃ z k, execute P k s = PMF.pure z ∧
      readback 1 z.mem = prior++observations.flatten ∧
      z.mem 117 = 10 ∧ z.mem 119 = 0 ∧ z.pc = 1036 := by
  intro P s
  obtain ⟨z,k,_,_,r,_,_,_,_,_,go,pc,_,count,_,left,_⟩ := two_trees
  exact ⟨z,k,go,(r.online online_records).2.1,count,left,pc⟩

/-- The empty forest only tests 119 and leaves via the two-instruction
transfer. No descriptor, allocation or input table is needed. -/
theorem no_trees {n base : ℕ} {xs : List (Vec n)} {s : CPU} {P : Image}
    (c : Controller base 0 xs s.mem) (live : s.halted = false)
    (site : At P s.pc (Forest.image s.pc)) :
    ∃ z, execute P 3 s = PMF.pure z ∧ z.mem = s.mem.update ctl 1 ∧
      z.pc = s.pc+993 ∧ Controller base 0 xs z.mem ∧ RouteKeysRAM.Paid P s z 3 := by
  have ready : Forest.Ready base xs [] s.mem :=
    ⟨c,⟨base,c.high,by simp,wordsAt_nil _ _⟩,fun _ h => by cases h⟩
  obtain ⟨z,r⟩ := Forest.done ready live site
  have ret := r.returned live site
  have mem : z.mem = s.mem.update ctl 1 := by cases r.history with | done _ _ eq => exact eq
  exact ⟨z,r.run,mem,ret.pc,by rw [mem]; exact Forest.ctrl c,RouteKeysRAM.paid_of_run r.run ret.live⟩

#print axioms empty_table
#print axioms online_records
#print axioms online_run
#print axioms no_trees

end Tests
end CVPRelease.AppendRoots
