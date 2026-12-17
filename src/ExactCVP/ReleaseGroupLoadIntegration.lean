import ExactCVP.ReleaseGroupLoadRepeat

/-! # One host for build, initialization, and two successive loads -/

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

open GroupSlice (records)
open GroupBuild (plan groups)

def buildTwo : Text := .seq buildInit twoVisits
def combinedProgram (pc : ℕ) : Program := fragment ctl (lowered buildTwo) pc

theorem combined_clean : coinFree (lowered buildTwo) = true := coinFree_seq init_clean two_clean

theorem combined_size : (lowered buildTwo).size = 1984 := rfl

theorem combined_length (pc : ℕ) : (combinedProgram pc).length = 1984 := by
  rw [combinedProgram, LinftySVP.Algorithm.Structured.fragment_length, combined_size]

variable {W : Window} {b : Bases} {r g m n u j k i a : ℕ} {s v z : Memory}
  {raw : List (Pair n)} {p : Pairs raw.length u} {A : IntTable u n}
  {C : Cleared m n} {h d : Coeff n} {P : Program} {t q : State}

variable {x : GroupBuild.Sources} {y w : ℕ} {Y : IntTable y n} {ids : Pairs r u}

/-- The second call starts with the first call's used temporary buffers,
the same 173, and the cursor advanced by two instructions. Every cost
in the sum is charged to the actual running clock of this host. -/
theorem build_two_placed (space : GroupBuild.Space x u r y m n)
    (e : GroupBuild.Entry x C A Y h ids t.mem) (bd : GroupBuild.Bounds w C A Y h)
    (hj : 1 < groups A ids) (live : t.halted = false)
    (code : At P t.pc (combinedProgram t.pc)) :
    let b := ofPlan (plan x r y m n)
    let raw := records A ids
    let p := reindex A ids
    let d := (chosen raw)[0]'(Nat.zero_lt_of_lt hj)
    let e := (chosen raw)[1]'hj
    let U := GroupBuild.window x u r y m n w
    let unit := fee b C A h p (t.pc+1984)
    ∃ c a v z i k l,
      DistinctRows.Placed U (t.pc+424) buildInit P t c i
        (GroupBuild.ticks r y m n + 9) (initWrites x r y m n (groups A ids)) ∧
      Entry b 0 raw C A h p c.mem ∧ c.mem 22 = (groups A ids : ℤ) ∧
      Consecutive b raw d e 0 C A h p P c a v z k l ∧
      run P (i+(k+2+l)) t = PMF.pure z ∧ z.pc = t.pc+1984 ∧ z.halted = false ∧
      z.time ≤ t.time + U.unit (t.pc+424)*i + OnlineLimit.preparation raw unit d +
        (stepWindow b).unit (a.pc+2)*2 + OnlineLimit.preparation raw unit e := by
  change At P t.pc (fragment ctl (lowered (.seq buildInit twoVisits)) t.pc) at code
  obtain ⟨c, i, first, pc, entry, cnt⟩ := init_placed space e bd live code.first
  have next : At P c.pc (twoProgram c.pc) := by rw [pc]; exact code.second
  obtain ⟨a, v, z, k, l, both⟩ := two_placed entry hj first.live next
  refine ⟨c, a, v, z, i, k, l, first, entry, cnt, both, ?_, ?_, both.second.live, ?_⟩
  · rw [LinftySVP.Algorithm.run_add, first.path, PMF.pure_bind, both.path]
  · rw [both.pc, pc]
  · have price := both.price
    rw [show c.pc+1560 = t.pc+1984 by omega] at price
    exact price.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right first.time _) _) _)

#print axioms buildTwo
#print axioms combinedProgram
#print axioms combined_length
#print axioms build_two_placed

end CVPRelease.GroupLoad
