import ExactCVP.ReleaseTabAllocateTests

/-! A two-tree end-to-end test with unused reservation space and dirty
workspace. The second tree contributes the final copy of a repeated row. -/

namespace CVPRelease.TabAllocate

open LinftySVP.Algorithm (Memory Program State run addressBits bits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (TableAt RowAt ExactRun)
open TableRows (distinct select score margin)
open TabSelect (Scalars Buffers Represents answer dataWidth digits)

namespace Test
open TabSelect.Test (c X y A t qSq row representation)
open AppendRoots.Forest (Tree roots)
open AppendRoots.Tests (memory trees prior tree₁ tree₂ values)

def base : Bases := ⟨280, 293, 298, 322⟩

theorem forest_ready : AppendRoots.Forest.Ready 280 prior trees (side memory) := by
  have r := AppendRoots.Tests.ready
  refine ⟨r.controller.keep ?_ ?_, ?_, ?_⟩
  · intro q lo up
    exact side_same _ (by omega) (by omega)
  · intro q lo up
    change q < 282 at up
    exact side_same _ (by omega) (by omega)
  · obtain ⟨p, lo, pos, words⟩ := r.descriptors
    refine ⟨p, lo, pos, ?_⟩
    intro i
    have len : i.val < 20 := i.isLt
    change p+10*2 = 280 at pos
    exact (side_same _ (i := p+i.val) (by omega) (by omega)).trans (words i)
  · intro t ht
    apply PeelRAM.resident_transfer (r.data t ht)
    intro q mem
    have high : 300 ≤ q := by
      rcases List.mem_cons.mp ht with rfl | ht
      · simp only [RouteKeysRAM.sources, tree₁, Tree.source, AppendRoots.Tests.first,
          LayerInit.Source.table, Finset.mem_union, mem_rg] at mem
        omega
      · obtain rfl := List.mem_singleton.mp ht
        simp only [RouteKeysRAM.sources, tree₂, Tree.source, AppendRoots.Tests.second,
          LayerInit.Source.table, Finset.mem_union, mem_rg] at mem
        omega
    exact side_same _ (by omega) (by omega)

theorem forest_apart : Apart base 2 1 (AppendRoots.cursor base.raw prior)
    (AppendRoots.Forest.finish base.raw prior trees) := by
  intro q mem
  right
  rw [AppendRoots.Forest.finish, AppendRoots.cursor, values.2.1]
  simp only [sources, base, Finset.mem_union, mem_rg] at mem ⊢
  omega

theorem forest_frontier : forestFree base.free trees = 389 := by
  change (PeelRAM.bottom AppendRoots.Tests.second).p = 389
  rw [PeelRAM.bottom_step (k := 0) (by rfl), PeelRAM.bottom_zero (by rfl), PeelRAM.next_ptr]
  rfl

theorem decode_one (vs : List (Coeff 1)) : (cw vs).map row = vs := by
  induction vs with
  | nil => rfl
  | cons x vs ih =>
    change (row (x 0)) :: (cw vs).map row = _
    have eq : row (x 0) = x := funext fun i => by fin_cases i; rfl
    rw [ih, eq]

def chronological := [42,-9,-3,-2,-1,-2,-1,0,3,-1].map row
def retainedRows := [-2,0,-1].map row

theorem actual : prior ++ roots trees = chronological := by
  rw [← decode_one (prior ++ roots trees), values.1]
  rfl

theorem observed : answer c A t qSq chronological = retainedRows := by
  have test : cw (answer c A t qSq chronological) = [-2,0,-1] := by decide +kernel
  rw [← decode_one (answer c A t qSq chronological), test]
  rfl

/-- The real loop uses one shared peel site. After two iterations,
the 10 actual rows give 7 distinct rows, of which 3 meet the closed
cutoff. The discarded earlier copies of -1 include a first-tree copy. -/
theorem two_trees :
    let P := LayerInit.Tests.caller forestText 43
    let a := LayerInit.Tests.initial (side memory) 43
    ∃ b z i j, run P i a = PMF.pure b ∧ b.pc = 1036 ∧
      b.mem 117 = 10 ∧ b.mem 119 = 0 ∧ b.mem 113 = 389 ∧
      AppendRoots.readback 1 b.mem = chronological ∧
      run P (i+j) a = PMF.pure z ∧ z.pc = 1497 ∧ z.halted = false ∧
      DenomRAM.Billed P a z (i+j) ∧ z.mem 113 = 439 ∧ z.mem 218 = 429 ∧
      z.mem 215 = 7 ∧ z.mem 41 = 3 ∧ TrimRAM.readRows 1 z.mem = retainedRows ∧
      WordsAt z.mem 429 [-2,0,-1] ∧ origin 389 10 z.mem 2 = 9 ∧
      (∀ f ≤ i+j, ∀ v ∈ (run P f a).support, v.mem 290 = a.mem 290 ∧ v.mem 147 = 24) := by
  intro P a
  have site : At P a.pc (forestProgram a.pc) := LayerInit.Tests.placed forestText 43
  have data : Retained base c X y a.mem := retained _ (by decide)
  obtain ⟨b, z, i, j, forest, both, free, read, law, pc, live, top, out, _, bank, _⟩ :=
    forest_placed (a := a) (D := base) AppendRoots.Tests.layout forest_ready data forest_apart
      (by intro h; contradiction) representation rfl site
  have value := both.select.value
  change Result (forestBases base trees) c X y A t qSq (prior ++ roots trees) z.mem at value
  rw [actual] at value
  have new : (forestBases base trees).free = 389 := forest_frontier
  have originEq : origin 389 10 z.mem 2 = 9 := by
    have log := value.origins
    rw [observed] at log
    obtain ⟨h, k, slot, id, _, raw, last, _⟩ := log ⟨2, by decide⟩
    have lo : 9 ≤ k.val := last ⟨9, by decide⟩ rfl
    have hi : k.val < 10 := k.isLt
    simp only [buffers, new] at slot id
    change z.mem (389+10+2) = (h.val : ℤ) at slot
    change z.mem (389+10+10+h.val) = (k.val : ℤ) at id
    rw [origin, slot, Int.toNat_natCast, id]
    omega
  have rows := value.cells
  rw [observed, new] at rows
  have kept := value.result.active
  rw [show (distinct chronological).length = 7 by decide +kernel] at kept
  have ef : forestFree base.free trees = 389 := forest_frontier
  have len : (prior ++ (trees.map Tree.roots).flatten).length = 10 := values.2.1
  rw [ef] at free
  rw [ef, len] at top out
  refine ⟨b, z, i, j, both.prior, both.site, forest.result.stored.trans (by rw [values.2.1]; rfl),
    forest.result.remaining, free, read.trans actual, law, pc, live, both.bill, top, out, kept,
    by rw [value.count, observed]; rfl, value.read.trans observed,
    (PeelRAM.words_iff ..).mpr rows, originEq, ?_⟩
  intro f le v mem
  refine ⟨?_, (bank _ le _ mem 147 (by decide) (by decide)).trans data.durable.denominator⟩
  apply both.writes.frame _ le _ mem
  rw [Finset.mem_union, not_or]
  constructor
  · intro hit
    have q := AppendRoots.Forest.high_frame AppendRoots.Tests.layout (q := 290) (by decide) hit
    have endEq : AppendRoots.Forest.finish 280 prior trees = 290 := by
      rw [AppendRoots.Forest.finish, AppendRoots.cursor, values.2.1]
    omega
  · intro hit
    have q := location (TabSelect.distinct_le _) (TabSelect.answer_le ..) hit
    rcases q with reg | area
    · have := regs_low reg
      omega
    · rw [new] at area
      omega

#print axioms forest_ready
#print axioms forest_frontier
#print axioms actual
#print axioms observed
#print axioms two_trees

end Test
end CVPRelease.TabAllocate
