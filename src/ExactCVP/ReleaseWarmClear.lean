import ExactCVP.ReleaseWarmTargets
import ExactCVP.ReleaseDenomRAM
import ExactCVP.ReleaseGramRebase
import ExactCVP.ReleaseWarm
import ExactCVP.ReleaseWarmClearChecks

/-!
# Paid handoff from a warm tape to two list inputs

`text` has 293 instructions. It expects the unmodified return convention of
`WarmTargets.Result`, the saved row count in 209, and the next free address
f in 213. It reads the original tags and returns a new cursor in 213.
There is no bound on old scratch, on old output cells, or on the incoming
clock or peak. All arithmetic, loads, stores, and control transfers are in
the fixed image. The status of each interval is part of the run proof.

For l = m*n+m the allocation consists of the following consecutive pieces.

* The first n words are the integer coefficients in original column order.
* Starting at `leftBase f n`, the first instance occupies 4*l+1 words.
  Its 2*l canonical fields are followed by l cleared words in score order,
  l in Gram order, and the positive product of its own denominators.
* The second instance at `rightBase f m n` has the same layout. Both input
  tables, both products, and both integer layouts remain live at the exit.
  The next free address is f+n+8*l+2, even at zero dimensions.

`release` packages the exact duration, the composable call, both consumer
interfaces and the return in every host placement. `cost_eq` and
`Placed.polynomial` give the polynomial log-cost bound, and `Placed.bill`
records the actual charge at every step. `automatic` infers a field bound.
`packed_auto` recovers both missing descriptors directly from packed cursors.
`tagged` and `sampled` save m before running the warm computation.

`sampled_release` gives one joint law for the two rational targets and
the shift, as observed from the cleared words. Its continuation is the
original two list builders followed by the caller's search. The optional
`Caches.linked` and `Caches.trialText` images also compute both Gram caches.
Only this extra Gram computation requires independent columns.
-/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory Program State run)
open LinftySVP.Algorithm.Structured (At)
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis fractions)
open ActualTags (queries bitLift)
open WarmTargets (Bases)
open CVP CVP.IntegerAveraging

variable {W : Window} {s : Memory} {P : Program} {x : State} {d : Bases}
  {f b m n p : ℕ} {B : Basis m n} {t : Fin m → ℚ} {w : Fin n → Bool}

/-- All views of one side have the same integer scale. Its value is
read from its own high word, so the next call may overwrite register 220. -/
structure ForList (p : ℕ) (B : Basis m n) (t : Fin m → ℚ) (s : Memory) : Prop where
  raw : WordsAt s p ((CVPRelease.Input.fields B t).drop 2)
  product : s (scaleAt p m n) = (DenomRAM.product (DenomRAM.pairs B t) : ℤ)
  scale : s (scaleAt p m n) = (Twice.inputDen B t : ℤ)
  positive : 0 < s (scaleAt p m n)
  score : Edge.TableAt s (scoreBase p m n) (ScoreRAM.clearedX B t)
  target : Edge.RowAt s (scoreBase p m n + m*n) (ScoreRAM.clearedV B t)
  twice : ∀ v u, Twice.Placement t v u →
    WordsAt s (scoreBase p m n) (DenomRAM.packed (Twice.prepare B t v u))
  gram : GramRAM.Packed s (gramBase p m n) (GramScale.columns B t) (GramScale.rhs B t)
  represents : GramRebase.Represents (readX s p m n) (readV s p m n) (s (scaleAt p m n)) B t

theorem Cleared.forList (h : Cleared p B t s) : ForList p B t s :=
  ⟨h.fields, h.product.1, h.scale, h.product.2.2, h.scoring.1, h.scoring.2,
    fun _ _ placement => h.twice placement, h.packed, h.gram.2.2⟩

/-- One return memory works for every relocation. The prefix property
includes the input and output endpoints. The exact bill and polynomial
envelope refer to the same run as the physical readback. -/
theorem release (place : WarmTargets.Layout W d m n) (alloc : W.hi ≤ f)
    (h : WarmTargets.Result d b B t w s) (matrix : ∀ i j, WarmTargets.Fits b (B i j))
    (height : s 209 = (m : ℤ)) (free : s 213 = (f : ℤ)) :
    let k := ticks m n
    let E := footprint f m n
    Runs (window f m n b) text s k E (fun u =>
      Result d f b B t w u ∧ WordsAt u f (List.ofFn (bitLift w)) ∧
      ForList (leftBase f n) B (queries B t w).1 u ∧
      ForList (rightBase f m n) B (queries B t w).2 u ∧
      observe u f m n = (queries B t w, bitLift w) ∧
      ∀ (Q : Program) (a : State), a.mem = s → a.halted = false → At Q a.pc (code a.pc) →
        ∃ y, y.mem = u ∧ Placed d f b B t w Q a y ∧
          TapeRAM.PrefixSafe Q a k (cost m n b (addresses f m n a.pc)) E ∧
          (∀ j ≤ k, ∀ z ∈ (run Q j a).support, ∀ i, 257 < i → i < f → z.mem i = s i) ∧
          ∀ fuel, run Q (k+fuel) a = run Q fuel y) ∧ PrefixIn text s k E := by
  intro k E
  obtain ⟨u, path, result⟩ := warm_clear_exact place alloc h matrix height free
  refine ⟨path.runs ⟨result, Edge.rowAt_iff_words.mp result.shift, result.left.forList,
    result.right.forList, result.read, ?_⟩, path.writes⟩
  rintro Q a rfl live here
  obtain ⟨y, ret⟩ := placed place alloc h matrix height free live here
  obtain ⟨v, mem, _, _, spans⟩ := path.steps a rfl
  have member : y ∈ (run Q (ticks m n) a).support := by rw [ret.deterministic]; simp
  rw [(spans Q live here _ le_rfl).run, PMF.mem_support_pure_iff] at member
  exact ⟨y, member.symm ▸ mem, ret, ret.prefix_safe,
    fun _ hj _ hz => (ret.preserved place alloc h hj hz).2.1, ret.resume⟩

/-- The physical sampler, both clearings, and the actual warm continuation.
The observer needs no logical label to recover the inputs of either builder. -/
theorem sampled_release (place : WarmTargets.Layout W d m n) (alloc : W.hi ≤ f)
    (apart : WarmTargets.TapeApart d m n) (fields : WarmTargets.Widths b B t)
    (regs : WarmTargets.Regs x.mem d n m) (mat : WordsAt x.mem d.matrix (qm B))
    (tgt : WordsAt x.mem d.target (fractions (List.ofFn t))) (free : x.mem 213 = (f : ℤ))
    (live : x.halted = false) (here : At P x.pc (TapeRAM.image sampled x.pc)) :
    ∃ μ : PMF (Flow.Exit (Fin n → Bool)),
      Sampled P x W.hi f b d B t μ ∧
      μ.map (fun e => observe e.state.mem f m n) =
        (Draw.fairBits n).map (fun v => (queries B t v, bitLift v)) ∧
      ∀ (u v : ℚ) (us : List (Vec n)) (c : CVP.Parameters.Schedule) (search : Warm.Search n PMF),
        (μ.bind fun e => builders e.state.mem f m n u v us RecPlan.fair c search) =
          Warm.trial B t u v us RecPlan.fair c search := by
  obtain ⟨μ, law⟩ := sampled_law place alloc apart fields regs mat tgt free live here
  exact ⟨μ, law, law.joint, law.trial⟩

#print axioms text
#print axioms code
#print axioms clean
#print axioms ticks_eq
#print axioms cost_eq
#print axioms warm_clear_exact
#print axioms warm_clear
#print axioms Placed.polynomial
#print axioms Placed.preserved
#print axioms Placed.temporary
#print axioms Cleared.forList
#print axioms release
#print axioms automatic
#print axioms packed_auto
#print axioms tagged_placed
#print axioms sampled
#print axioms full_sampled
#print axioms Sampled.resources
#print axioms sampled_release
#print axioms Caches.linked
#print axioms Caches.linked_runs
#print axioms Caches.linked_placed
#print axioms Caches.trialText
#print axioms Caches.trial_law

end CVPRelease.WarmClear
