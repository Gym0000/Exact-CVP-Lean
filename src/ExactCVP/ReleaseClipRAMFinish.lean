import ExactCVP.ReleaseClipRAMRestore

/-! # One placed execution from a service reply to a clipped coefficient -/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

open Chunks (blockLog indirect)
open Edge (Observed Log loopLog)
open ScoreRAM (Traced)

variable {W : Window} {s y : Memory} {p q r m n u w : ℕ} {e : ℤ}
  {A : Spec.Basis m n} {X : IntTable m n} {z : Spec.Coeff n}
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.Structured (At fragment SameOutside)

variable {P : Program} {x b : State} {H L : ℕ}
open NetTape (Plan)
variable {d v : ℕ} {plan : Plan m n} {reply : Option (Spec.Coeff n)}

theorem finish_run (lay : FinishLayout W d v p q r m n)
    (h : MatVec.FinishInput d v r w plan reply s) (orig : Original p q u e X s)
    (scaled : Scaled A X e) (hx : FitsTable w X) (he : bits e ≤ w)
    (hw : 3*w ≤ W.width) (wide : width (MatVec.outWidth w n) m n u ≤ (W.env 0).width) :
    Runs W finishText s (finishBudget w m n u) (finishWrites q r m n) (fun y =>
      Finished d v p q r u w e A X (plan.finish reply) y ∧ SameOutside (finishWrites q r m n) s y) := by
  obtain ⟨a, k, dec, cost, ans, hz⟩ := MatVec.finish_path lay.decoder h hw
  obtain ⟨src, inst⟩ := decoder_keep lay (sources_of_finish h) orig dec.frame
  obtain ⟨b, rest, out⟩ := after_exact lay src inst ans scaled hx hz he wide
  have sub : MatVec.writes r n ⊆ finishWrites q r m n := Finset.subset_union_left
  have path := (dec.enlarge sub).seq (rest.enlarge Finset.subset_union_right)
  refine ⟨b, _, path.steps, ?_, ⟨out, path.frame⟩, path.frame, path.writes⟩
  unfold finishBudget afterTicks
  exact Nat.add_le_add cost (Nat.add_le_add_left (Nat.add_le_add_right (ticks_le ..) _) _)

/-- Both phases share a single placement and an actual intermediate state.
The first phase includes MatVec's normalization and all rejection paths. -/
theorem finish_placed (lay : FinishLayout W d v p q r m n)
    (h : MatVec.FinishInput d v r w plan reply x.mem) (orig : Original p q u e X x.mem)
    (scaled : Scaled A X e) (hx : FitsTable w X) (he : bits e ≤ w)
    (hw : 3*w ≤ W.width) (wide : width (MatVec.outWidth w n) m n u ≤ (W.env 0).width)
    (live : x.halted = false) (here : At P x.pc (finishProgram x.pc)) (limit : x.pc+179 ≤ L) :
    let raw := plan.finish reply
    let tail := afterTicks m n u (Moves.inside A u raw)
    ∃ a b k, MatVec.Returned W L P x a d v r n 96 k (MatVec.outWidth w n) raw ∧
      Span W L P a b tail ∧ Span W L P x b (k+tail) ∧
      k+tail ≤ finishBudget w m n u ∧ b.time ≤ x.time + W.unit L * finishBudget w m n u ∧
      b.pc = x.pc+179 ∧ b.halted = false ∧ Finished d v p q r u w e A X raw b.mem ∧
      WritePrefix P x (k+tail) (finishWrites q r m n) ∧
      ∀ j ≤ k+tail, ∀ c ∈ (run P j x).support, SameOutside (finishWrites q r m n) x.mem c.mem := by
  have place : At P x.pc (fragment ctl (lowered (.seq MatVec.decodeText afterText)) x.pc) := here
  obtain ⟨a, k, dec, cost, _⟩ := MatVec.finish_placed lay.decoder h hw live place.first (L := L)
    (by omega)
  have fr := dec.frame k le_rfl a (by rw [dec.execution]; simp)
  obtain ⟨src, inst⟩ := decoder_keep lay (sources_of_finish h) orig fr
  have hz : Fits (MatVec.outWidth w n) (plan.finish reply) := by
    intro i
    rw [← dec.result i]
    exact dec.widthBound i
  obtain ⟨_, path, out⟩ := after_exact lay src inst dec.result scaled hx hz he wide
  have pc := dec.pc
  have here' : At P a.pc (fragment ctl (lowered afterText) a.pc) := by
    rw [pc]
    exact place.second
  have last : a.pc + (lowered afterText).size ≤ L := by change a.pc+83 ≤ L; omega
  obtain ⟨b, next, running, result, span, _, wr, _⟩ :=
    path.placed (post := Finished d v p q r u w e A X (plan.finish reply)) out P a rfl
      dec.live here' L last
  have total := dec.span.join span
  have bound : k + afterTicks m n u (Moves.inside A u (plan.finish reply)) ≤
      finishBudget w m n u :=
    Nat.add_le_add cost (Nat.add_le_add_left (Nat.add_le_add_right (ticks_le ..) _) _)
  have pre := writePrefix_append dec.execution (writePrefix_mono dec.writesOnly
    (show MatVec.writes r n ⊆ finishWrites q r m n from Finset.subset_union_left))
    (writePrefix_mono wr Finset.subset_union_right)
  change b.pc = a.pc+83 at next
  exact ⟨a, b, k, dec, span, total, bound, total.time.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _), by omega, running, result,
    pre, pre.frame⟩

/-- A single explicit payload width suffices for both parts. -/
theorem finish_width (H w m n u : ℕ) :
    let W := window H (MatVec.outWidth w n) m n u
    3*w ≤ W.width ∧ width (MatVec.outWidth w n) m n u ≤ (W.env 0).width := by
  refine ⟨?_, window_wide ..⟩
  simp only [window, width, MatVec.outWidth, ScoreRAM.scoreWidth, ScoreRAM.dotWidth]
  omega

#print axioms finish_run
#print axioms finish_placed
#print axioms finish_width

end CVPRelease.ClipRAM
