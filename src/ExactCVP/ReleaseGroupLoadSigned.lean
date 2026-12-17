import ExactCVP.ReleaseGroupLoadIntegration

/-! # Signed nonuniform groups, repeated rows and repeated source pairs -/

namespace CVPRelease.GroupLoad

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable)
open Split (IntTable)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Spec (Coeff)
open Twice (Pair Cleared keepRows selectPairs)
open TileRows (chosen)
open DualDedup (Before sliceIDs sourceWidth pipelineWindow pipelineWrites pipelineTicks finish advance)
open DedupPayload (dataWidth)

namespace Test

open GroupBuild.Test (bases original firstRows secondRows shift pairs count chosen_order)
open DualDedup (kept)

def B := ofPlan (GroupBuild.plan bases 5 2 2 1)
def raw := GroupSlice.records firstRows pairs
def all := reindex firstRows pairs
def one : Pairs 3 3 := ![(0,1),(1,0),(0,1)]
def zero : Pairs 2 3 := ![(0,2),(0,0)]

def X {r : ℕ} (ids : Pairs r 3) := mids original firstRows shift ids
def Y {r : ℕ} (ids : Pairs r 3) := deltas original firstRows ids

theorem selected :
    List.ofFn (sliceIDs raw ![1] all) = List.ofFn one ∧
    List.ofFn (sliceIDs raw ![0] all) = List.ofFn zero := by
  decide

theorem ranks_one : kept (X one) = [2] ∧ kept (Y one) = [1,2] := by decide
theorem ranks_zero : kept (X zero) = [0,1] ∧ kept (Y zero) = [0,1] := by decide

def First (s : Memory) : Prop :=
  s 172 = 0 ∧ s 173 = 345 ∧ s 211 = 3 ∧ s 235 = 1 ∧ s 22 = 2 ∧ s 234 = 417 ∧
  s 236 = 384 ∧ s 237 = 390 ∧ s 217 = 405 ∧ s 221 = 411 ∧
  WordsAt s 381 [2] ∧ WordsAt s 384 [8,-13] ∧ WordsAt s 390 [0,1] ∧
  WordsAt s 402 [1,2] ∧ WordsAt s 405 [-10,15,10,-15] ∧ WordsAt s 411 [1,0,0,1]

def Second (s : Memory) : Prop :=
  s 172 = 1 ∧ s 173 = 345 ∧ s 211 = 2 ∧ s 235 = 2 ∧ s 22 = 2 ∧ s 234 = 403 ∧
  s 236 = 381 ∧ s 237 = 385 ∧ s 217 = 395 ∧ s 221 = 399 ∧
  WordsAt s 379 [0,1] ∧ WordsAt s 381 [10,-16,18,-28] ∧ WordsAt s 385 [0,2,0,0] ∧
  WordsAt s 393 [0,1] ∧ WordsAt s 395 [8,-12,0,0] ∧ WordsAt s 399 [0,2,0,0]

variable {W : Window} {s z : Memory} {k : ℕ}

theorem read_first (o : Visit W B 0 raw ![1] original firstRows shift all s z k) : First z := by
  have out : DualDedup.Result 375 (X one) (Y one) (idTable one) z :=
    DualDedup.transfer_ids (fun _ ids => DualDedup.Result 375 (X ids) (Y ids) (idTable ids) z)
      selected.1 o.group.physical
  have wc := out.w.count
  have zc := out.z.count
  obtain ⟨wp, wx, wi⟩ := out.mid.words
  obtain ⟨zp, zx, zi⟩ := out.delta.words
  rw [ranks_one.1] at wc wp wx wi
  rw [ranks_one.2] at zc zp zx zi
  exact ⟨o.entry.bank.index, o.entry.bank.free, out.count, wc, zc, out.next,
    out.w.dest, out.w.ids, out.z.dest, out.z.ids, wp, wx, wi, zp, zx, zi⟩

theorem read_second (o : Visit W B 1 raw ![0] original firstRows shift all s z k) : Second z := by
  have out : DualDedup.Result 375 (X zero) (Y zero) (idTable zero) z :=
    DualDedup.transfer_ids (fun _ ids => DualDedup.Result 375 (X ids) (Y ids) (idTable ids) z)
      selected.2 o.group.physical
  have wc := out.w.count
  have zc := out.z.count
  obtain ⟨wp, wx, wi⟩ := out.mid.words
  obtain ⟨zp, zx, zi⟩ := out.delta.words
  rw [ranks_zero.1] at wc wp wx wi
  rw [ranks_zero.2] at zc zp zx zi
  exact ⟨o.entry.bank.index, o.entry.bank.free, out.count, wc, zc, out.next,
    out.w.dest, out.w.ids, out.z.dest, out.z.ids, wp, wx, wi, zp, zx, zi⟩

#print axioms selected
#print axioms ranks_one
#print axioms ranks_zero
#print axioms read_first
#print axioms read_second

end Test

end CVPRelease.GroupLoad
