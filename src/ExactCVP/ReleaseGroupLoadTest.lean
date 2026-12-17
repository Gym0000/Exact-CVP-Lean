import ExactCVP.ReleaseGroupLoadSigned

/-! # A nonzero host placement and dirty storage across visits -/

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

def host : Program := [.halt,.halt] ++ combinedProgram 2 ++ [.const 234 (-1),.halt]

theorem embedded : At host 2 (combinedProgram 2) := DualDedup.Test.in_host _

noncomputable def start (t : State) : State :=
  {t with mem := GroupBuild.Test.entry t.mem, pc := 2, halted := false}

theorem many : 1 < GroupBuild.groups firstRows pairs := by rw [count]; decide

theorem keys :
    (chosen (GroupSlice.records firstRows pairs))[0]'(Nat.zero_lt_of_lt many) = ![1] ∧
    (chosen (GroupSlice.records firstRows pairs))[1]'many = ![0] := by
  simp only [chosen_order]
  exact ⟨rfl,rfl⟩

theorem sentinel {s : Memory} (out : First s) : s 408 = -15 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, data, _⟩ := out
  exact data ⟨3, by decide⟩

/-- The second, smaller visit lowers the frontier. In particular 408,
previously a signed output word, has not been cleared or touched. The
host instruction immediately after both visits has not run. -/
theorem signed (t : State) :
    ∃ a z i k l, run host (i+k) (start t) = PMF.pure a ∧ First a.mem ∧
      run host (i+(k+2+l)) (start t) = PMF.pure z ∧ z.pc = 1986 ∧ z.halted = false ∧
      host[z.pc]? = some (.const 234 (-1)) ∧ Second z.mem ∧ z.mem 408 = -15 ∧
      z.mem 257 = t.mem 257 ∧
      Entry B 1 raw original firstRows shift all z.mem ∧
      ∃ v, run host 2 a = PMF.pure v ∧ run host l v = PMF.pure z ∧
        ∀ j ≤ l, ∀ y ∈ (run host j v).support, y.mem 408 = -15 := by
  obtain ⟨c, a, v, z, i, k, l, build, _, _, both, path, pc, live, _⟩ :=
    build_two_placed (t := start t) GroupBuild.Test.layout (GroupBuild.Test.data t.mem)
      GroupBuild.Test.bounds many rfl embedded
  have one := both.first.visit
  have two := both.second.visit
  rw [keys.1] at one
  rw [keys.2] at two
  have first := read_first one
  have second := read_second two
  have upper : 403 ≤ 408 := by decide
  have keep : z.mem 408 = v.mem 408 :=
    (two.frontier.2 408 (by rw [second.2.2.2.2.2.1]; exact upper))
  have earlier := both.step.frame 408 (by decide)
  have lo : c.mem 257 = (start t).mem 257 := by
    apply build.frame
    rw [initWrites, Finset.mem_union, mem_rg]
    refine fun h => h.elim (fun e => ?_) (by omega)
    rcases GroupBuild.write_location e with low | high
    · unfold GroupBuild.Low at low
      omega
    · simp only [bases] at high
      omega
  have old := GroupBuild.Test.outside t.mem 257 (by decide) (by decide)
  have len : (([.halt,.halt] : Program) ++ combinedProgram 2).length = 1986 := by
    rw [List.length_append, combined_length]
    rfl
  change z.pc = 1986 at pc
  refine ⟨a, z, i, k, l, ?_, first, path, pc, live, ?_, second,
    keep.trans (earlier.trans (sentinel first)),
    (both.prior 257 (by decide) (by decide)).trans (lo.trans old), two.entry, ?_⟩
  · rw [LinftySVP.Algorithm.run_add, build.path, PMF.pure_bind, both.first.path]
  · rw [pc, host, List.getElem?_append_right len.le, len]
    rfl
  · refine ⟨v, both.step.path, both.second.path, ?_⟩
    intro j hj y hy
    have saved := (both.second.saved j hj y hy).1
    rw [keys.2] at saved
    exact (saved.future 408 (by decide)).trans (earlier.trans (sentinel first))

#print axioms host
#print axioms embedded
#print axioms signed

end Test

end CVPRelease.GroupLoad
