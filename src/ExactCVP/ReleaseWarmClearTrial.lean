import ExactCVP.ReleaseWarmClearLinked
import ExactCVP.ReleaseWarmClearCost

/-!
# The sampled law also survives both optional cache calls

The original tag is retained in the logical label for composition. The
actual observer and the two list builders use only the exit memory.
-/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

namespace Caches
open TapeRAM (Tape image)
open WarmTargets (Bases)
open CVP CVP.IntegerAveraging

def trialText : Text := .seq sampled both
def trialTicks (m n b : ℕ) := sampledTicks m n b + bothTicks m n
def trialWrites (d : Bases) (f m n : ℕ) := sampledWrites d f m n ∪ bothWrites f m n

theorem trial_size : (lowered trialText).size = 776 := rfl

variable {W : Window} {P : Program} {x : State} {d : Bases} {f m n b hi : ℕ}
  {B : Basis m n} {t : Fin m → ℚ} {s : Memory} {w : Tape n}

theorem Complete.atTag {M : Type → Type} [Monad M] (h : Complete d f B t w s)
    (u v : ℚ) (us : List (Vec n)) (supply : RecPlan.SupplyBits M)
    (c : CVP.Parameters.Schedule) (search : Warm.Search n M) :
    builders s f m n u v us supply c search = Warm.atTag B t u v us supply c search w := by
  have tag : readTag s f n = w := by
    funext i
    rw [readTag, h.shift i, bitLift]
    cases w i <;> decide
  unfold builders
  rw [h.left.basis, h.observe_eq, tag]
  rfl

structure Trial (P : Program) (x : State) (hi f b : ℕ) (d : Bases)
    (B : Basis m n) (t : Fin m → ℚ) (μ : PMF (Flow.Exit (Tape n))) : Prop where
  segment : Flow.Segment P x (trialTicks m n b) μ
  joint : μ.map (fun e => observe e.state.mem f m n) =
    (Draw.fairBits n).map (fun v => (queries B t v, bitLift v))
  exits : ∀ e ∈ μ.support, Complete d f B t e.value e.state.mem ∧
    e.state.pc = x.pc + 776 ∧ e.state.halted = false ∧
    SameOutside (trialWrites d f m n) x.mem e.state.mem ∧
    e.state.time ≤ x.time + (sampledCost d f m n b hi P.length +
      (cacheWindow f m n b).unit P.length * bothTicks m n)
  continuation : ∀ (u v : ℚ) (us : List (Vec n)) (c : CVP.Parameters.Schedule)
    (search : Warm.Search n PMF),
    (μ.bind fun e => builders e.state.mem f m n u v us RecPlan.fair c search) =
      Warm.trial B t u v us RecPlan.fair c search

theorem trial_law (place : WarmTargets.Layout W d m n) (alloc : W.hi ≤ f)
    (apart : WarmTargets.TapeApart d m n) (fields : WarmTargets.Widths b B t)
    (regs : WarmTargets.Regs x.mem d n m) (mat : WarmTargets.MatrixAt x.mem d.matrix B)
    (tgt : WarmTargets.ArrayAt x.mem d.target t) (free : x.mem 213 = (f : ℤ))
    (rank : LinearIndependent ℚ B.col)
    (live : x.halted = false) (here : At P x.pc (image trialText x.pc)) :
    ∃ μ, Trial P x W.hi f b d B t μ := by
  obtain ⟨a, v, z, j, seg, _, _, paths⟩ := full_sampled place alloc apart fields regs
    mat tgt free live (P := P) here.first
  have tail (w : Tape n) : At P (z w).pc (image both (z w).pc) := by
    rw [(paths w).pc]
    exact here.second
  have low := (save_room place).trans_le alloc
  choose y calls using fun w => both_placed low (paths w).clear.result fields.matrix
    rank (paths w).clear.live (tail w)
  have full := surround (show run P 0 x = PMF.pure x from rfl) seg
    (fun w => (calls w).1.deterministic)
  simp only [Nat.zero_add] at full
  have done (w : Tape n) : Complete d f B t w (y w).mem :=
    complete_of_return place alloc (paths w).clear.result (calls w).1.frame (calls w).1.result
  refine ⟨_, full, ?_, ?_, ?_⟩
  · rw [PMF.map_comp]
    apply congrArg (PMF.map · (Draw.fairBits n))
    funext w
    exact (done w).observe_eq
  · intro e he
    obtain ⟨w, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp he
    have first := paths w
    have last := (calls w).1
    have time := last.time_bound (Pilot.B.drawPlacement_end (tail w) (by decide))
    refine ⟨done w, ?_, last.live, first.frame.union_trans last.frame,
      time.trans (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right first.clock _)⟩
    change (y w).pc = x.pc + 776
    rw [last.next, first.pc]
  · intro u v' us c search
    have law : Draw.fairBits n = RecPlan.fair n := by rw [Draw.fairBits_uniform]; rfl
    change _ = (RecPlan.fair n).bind (Warm.atTag B t u v' us RecPlan.fair c search)
    rw [← law, PMF.bind_map]
    apply Flow.bind_on
    intro w _
    exact (done w).atTag u v' us RecPlan.fair c search

#print axioms trialText
#print axioms trialTicks
#print axioms trial_law

end Caches
end CVPRelease.WarmClear
