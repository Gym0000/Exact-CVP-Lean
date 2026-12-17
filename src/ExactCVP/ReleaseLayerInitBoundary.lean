import ExactCVP.ReleaseLayerInitTests
import ExactCVP.ReleaseLayerInitResources

/-!
# Additional placement and allocation boundaries

Empty inputs still compute every address, protect the caller and reach
the next text. A nonzero matrix may remain live at a level with no rows.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image, run → execute

namespace CVPRelease.LayerInit.Tests
open RouteKeysRAM.Tests (sentinel)

def noRows : Source := ⟨1,1,0,0,fun i => Fin.elim0 i,fun _ _ => 1,fun i => Fin.elim0 i,
  272,257,272,272,3⟩

def matrixOnly (q : ℕ) : ℤ := if q < 272 then 1 else sentinel

theorem noRows_valid : Valid noRows := by constructor <;> decide

theorem noRows_input (B : ℕ) : Input noRows (seed noRows B matrixOnly) := by
  refine entry ⟨fun i => Fin.elim0 i,?_,fun i => Fin.elim0 i⟩
  change ∀ (i : Fin 15) (k : Fin 1), seed noRows B matrixOnly (257+i.val*1+k.val) =
    (noRows.M i k).val
  intro i k
  rw [high_cell (by omega) (by omega)]
  revert i k
  decide

theorem placed_empty_middle :
    let P := caller withMiddle 9
    let s := initial (seed noRows 0 matrixOnly) 9
    ∃ w z k, MiddleLinked P s noRows w z k ∧
      execute P 26 s = PMF.pure w ∧ w.pc = 40 ∧ w.mem 115 = 288 ∧
      AtSteps P 26 s (fun m op => ∀ q ∈ memoryAddresses m op, q ≤ 256) ∧
      execute P (26+k) s = PMF.pure z ∧ z.pc = 470 ∧ z.mem 212 = 0 ∧
      z.mem 115 = 288 ∧ z.mem 271 = 1 := by
  intro P s
  obtain ⟨w,z,k,l⟩ := withMiddle_placed (s := s) noRows_valid
    (middle_high (by decide)) (noRows_input 0) rfl (placed withMiddle 9)
  have r := l.initial.returned
  have out := l.returned.value
  exact ⟨w,z,k,l,r.span.run,l.initial.pc,r.value.endPtr,l.initial.no_high_access rfl,
    l.returned.span.run,l.returned.pc,out.emitted.input.args.count.trans (by decide),
    (out.kept _ (.inl (by decide))).trans r.value.endPtr,
    (out.input.entry ⟨14,by decide⟩ ⟨0,by decide⟩).trans (by decide)⟩

/-- With no possible partner the entire quota remains, even when it
is much larger than the original heap. Only the bit length affects the rate. -/
theorem placed_empty_root (B : ℕ) :
    let P := caller withRoot 12
    let s := initial (seed noRows B matrixOnly) 12
    ∃ w z k, RootLinked P s noRows B w z k ∧
      execute P 26 s = PMF.pure w ∧ w.pc = 43 ∧ w.mem 204 = (B : ℤ) ∧
      w.mem 115 = ((288+B*20 : ℕ) : ℤ) ∧
      AtSteps P 26 s (fun m op => ∀ q ∈ memoryAddresses m op, q ≤ 256) ∧
      execute P (26+k) s = PMF.pure z ∧ z.pc = 481 ∧ z.mem 212 = 0 ∧ z.mem 204 = (B : ℤ) ∧
      z.time ≤ s.time + joinedRate noRows.n noRows.j noRows.table.coeffBits
        noRows.table.pathBits noRows.u.size (2*noRows.N).size (address noRows B 12) := by
  intro P s
  obtain ⟨w,z,k,l⟩ := withRoot_placed (s := s) (B := B) noRows_valid
    (noRows_input B) (quota ..) rfl rfl (placed withRoot 12)
  have r := l.initial.returned
  have out := l.returned.value
  have len : (LayerJoin.topHits noRows.table B).length = 0 := by
    cases B <;> rfl
  have endPtr : w.mem 115 = ((noRows.topWindow B).hi : ℤ) := r.value.endPtr
  rw [Source.root_cells] at endPtr
  refine ⟨w,z,k,l,r.span.run,l.initial.pc,r.value.quota,endPtr,l.initial.no_high_access rfl,
    l.returned.span.run,l.returned.pc,out.emitted.input.args.count.trans (by rw [len]; rfl),
    out.remaining.trans (by rw [len,Nat.sub_zero]),?_⟩
  have time := root_time l
  rw [count,len,show noRows.u = 0 from rfl,Nat.zero_add,Nat.one_mul] at time
  exact time

/-- The single degenerate location excluded by the existing middle ABI.
The root ABI accepts this same fully empty allocation. -/
theorem lowest_empty :
    let a := empty 257 1
    (¬ LayerJoin.MiddleSpace a.midWindow a.table a.mid a.N) ∧
    LayerJoin.RootSpace (a.topWindow 0) a.table (a.top 0) a.N 0 ∧
    (a.topWindow 0).hi = 257 := by
  intro a
  have h : Valid a := empty_valid (by decide) (by decide)
  rw [middle_iff h]
  exact ⟨by unfold MiddleHigh; decide,root_space h 0,rfl⟩

end CVPRelease.LayerInit.Tests
