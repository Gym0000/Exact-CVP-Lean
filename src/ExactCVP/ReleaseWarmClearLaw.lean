import ExactCVP.ReleaseWarmClearSample

/-!
# Joint readback and the two list builders

The observation reads the two independently scaled target slices and
the integer row from physical memory. One map of the original sample
accounts for the entire triple. The final bind recovers the warm trial
for any search continuation.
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

open WarmTargets (Bases)
open TapeRAM (Tape image)
open CVP CVP.IntegerAveraging

variable {W : Window} {P : Program} {x : State} {d : Bases} {f m n b p hi : ℕ}
  {B : Basis m n} {t : Fin m → ℚ} {s : Memory} {w : Tape n}

structure Sampled (P : Program) (x : State) (hi f b : ℕ) (d : Bases)
    (B : Basis m n) (t : Fin m → ℚ) (μ : PMF (Flow.Exit (Tape n))) : Prop where
  segment : Flow.Segment P x (sampledTicks m n b) μ
  fair : μ.map Flow.Exit.value = Draw.fairBits n
  joint : μ.map (fun e => observe e.state.mem f m n) =
    (Draw.fairBits n).map (fun v => (queries B t v, bitLift v))
  exits : ∀ e ∈ μ.support, Result d f b B t e.value e.state.mem ∧
    e.state.pc = x.pc + 421 ∧ e.state.halted = false ∧
    SameOutside (sampledWrites d f m n) x.mem e.state.mem ∧
    e.state.time ≤ x.time + sampledCost d f m n b hi P.length ∧
    e.state.peak ≤ TapeRAM.baseline x + 2 * sampledCost d f m n b hi P.length

theorem sampled_law (place : WarmTargets.Layout W d m n) (alloc : W.hi ≤ f)
    (apart : WarmTargets.TapeApart d m n) (fields : WarmTargets.Widths b B t)
    (regs : WarmTargets.Regs x.mem d n m) (mat : WordsAt x.mem d.matrix (qm B))
    (tgt : WordsAt x.mem d.target (fractions (List.ofFn t))) (free : x.mem 213 = (f : ℤ))
    (live : x.halted = false) (here : At P x.pc (image sampled x.pc)) :
    ∃ μ, Sampled P x W.hi f b d B t μ := by
  obtain ⟨a, v, z, j, seg, _, _, paths⟩ := full_sampled place alloc apart fields regs
    ((WarmTargets.qm_iff ..).mp mat) ((WarmTargets.array_words ..).mpr tgt) free live here
  refine ⟨_, seg, ?_, ?_, ?_⟩
  · rw [PMF.map_comp]
    exact PMF.map_id _
  · rw [PMF.map_comp]
    apply congrArg (PMF.map · (Draw.fairBits n))
    funext u
    exact (paths u).clear.result.read
  · intro e he
    obtain ⟨u, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp he
    have h := paths u
    exact ⟨h.clear.result, h.pc, h.clear.live, h.frame, h.clock, h.peak⟩

/-- Read the original basis through a Gram column and the corresponding
positive denominator. This observer requires no external rational input. -/
def readBasis (s : Memory) (p m n : ℕ) : Basis m n :=
  fun i j => (readX s p m n j i : ℚ) / (s (scaleAt p m n) : ℚ)

theorem Cleared.basis (h : Cleared p B t s) : readBasis s p m n = B := by
  have rep := h.gram.2.2
  funext i j
  unfold readBasis
  rw [rep.entry i j]
  exact mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr rep.pos.ne')

def readTag (s : Memory) (f n : ℕ) : Tape n := fun i => decide (s (f+i.val) = 1)

theorem Result.tag (h : Result d f b B t w s) : readTag s f n = w := by
  funext i
  rw [readTag, h.shift i, bitLift]
  cases w i <;> decide

/-- Semantic continuation of the machine exit using only the read words
for the basis, both targets, and the search tag. -/
def builders {M : Type → Type} [Monad M] (s : Memory) (f m n : ℕ)
    (u v : ℚ) (us : List (Vec n)) (supply : RecPlan.SupplyBits M)
    (c : CVP.Parameters.Schedule) (search : Warm.Search n M) :=
  let A := readBasis s (leftBase f n) m n
  let Y := (observe s f m n).1
  Warm.make A u v us supply c Y.1 >>= fun xs =>
    Warm.make A u v us supply c Y.2 >>= fun ys => search (readTag s f n) xs ys

theorem Result.atTag {M : Type → Type} [Monad M] (h : Result d f b B t w s)
    (u v : ℚ) (us : List (Vec n)) (supply : RecPlan.SupplyBits M)
    (c : CVP.Parameters.Schedule) (search : Warm.Search n M) :
    builders s f m n u v us supply c search = Warm.atTag B t u v us supply c search w := by
  unfold builders
  rw [h.left.basis, h.read, h.tag]
  rfl

theorem Sampled.trial {μ : PMF (Flow.Exit (Tape n))} (h : Sampled P x hi f b d B t μ)
    (u v : ℚ) (us : List (Vec n)) (c : CVP.Parameters.Schedule) (search : Warm.Search n PMF) :
    (μ.bind fun e => builders e.state.mem f m n u v us RecPlan.fair c search) =
      Warm.trial B t u v us RecPlan.fair c search := by
  have law : Draw.fairBits n = RecPlan.fair n := by rw [Draw.fairBits_uniform]; rfl
  change _ = (RecPlan.fair n).bind (Warm.atTag B t u v us RecPlan.fair c search)
  rw [← law, ← h.fair, PMF.bind_map]
  apply Flow.bind_on
  intro e he
  exact (h.exits e he).1.atTag u v us RecPlan.fair c search

#print axioms sampled_law
#print axioms Result.atTag
#print axioms Sampled.trial

end CVPRelease.WarmClear
