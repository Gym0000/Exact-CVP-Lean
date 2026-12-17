import ExactCVP.ReleaseTileCountPlaced
import ExactCVP.ReleaseTileCountSelected

/-! # The budget gate for the selected groups of a draw -/

namespace CVPRelease.TileCount

open CVP.BlockSearch BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule)
open CVP.Recombination Truncate Finset

theorem Certificate.result {w : Window} {code : Text} {m : Memory} {n B hi k : ℕ}
    {E : Finset ℕ} {post next : Memory → Prop} (h : Certificate w code m n B hi k E post)
    (value : ∀ u, SameOutside E m u → post u → next u) :
    Certificate w code m n B hi k E next := by
  obtain ⟨u, j, steps, le, done, fr, pre, placed⟩ := h
  exact ⟨u, j, steps, le, value u fr done, fr, pre, placed⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
    {L : AddSubgroup E} {n b : ℕ} {w : Window} {m : Memory} {p base : ℕ}

variable (c : Schedule) (coord : L ≃+ (Fin n → ℤ)) (x : E)
    (U V : Finset E) (φ : Draw (Nat.log 2 #U) n)

/-- Explicit closure of the generic counter hypothesis at the actual
meter value. Only the positive first branch uses an enumeration. -/
theorem draw_counts (r : Room w n (countBits b)) (hv : #V < 2^b)
    (stream : Meter.admitPairs c n #U #V (pairCount coord x U φ) = true →
      SelectedStream w b m p base coord U φ) :
    Counts w counter m (drawRequest c coord x U V φ) (countBits b) (Meter.blocks coord U V φ)
      (fuel n #(selected L coord U φ)) (footprint p) := by
  intro ok
  obtain ⟨order, enum, s⟩ := stream ok
  rw [← total_selected V enum, ← groupRows_length enum]
  exact counts (d := drawRequest c coord x U V φ) r hv (fun _ => s) ok

/-- The supplied draw theorem now runs a fixed counter with explicit fuel. -/
theorem draw_run (r : Room w n (countBits b)) (fit : (drawRequest c coord x U V φ).Fits b)
    (i : (drawRequest c coord x U V φ).AtInput m)
    (stream : Meter.admitPairs c n #U #V (pairCount coord x U φ) = true →
      SelectedStream w b m p base coord U φ) :
    Runs w program m (ticks n + 1 + fuel n #(selected L coord U φ)) (writes ∪ footprint p)
      (fun z => (drawRequest c coord x U V φ).Result (Meter.blocks coord U V φ) z ∧
        (finalBit z = true ↔
          drawPrice coord x U V (#U+#V) 1 (Meter.tile c n) φ ≤ 16*denseBudget c 2 n)) :=
  BudgetGate.draw_withCounter_run c coord x U V φ r (widenFits fit) i
    (draw_counts c coord x U V φ r fit.v stream)

/-- A specialization retaining the stored count, both flags, the original
request and the signed balance. No presence or width hypothesis about
the stream applies on first-test failure. -/
theorem draw_correct
    (r : Room w n (allowance (drawRequest c coord x U V φ).pass b))
    (fit : (drawRequest c coord x U V φ).Fits b) (i : (drawRequest c coord x U V φ).AtInput m)
    (stream : Meter.admitPairs c n #U #V (pairCount coord x U φ) = true →
      SelectedStream w b m p base coord U φ) :
    let d := drawRequest c coord x U V φ
    let g := #(selected L coord U φ)
    Certificate w program m n (allowance d.pass b) (accessEnd d.pass p base g)
      (programFuel d.pass n g) (domain d.pass p) (fun z =>
        Report d p (Meter.blocks coord U V φ) m z ∧
        (pairBit z = true ↔ #U+#V+pairCount coord x U φ ≤ Meter.limit c n) ∧
        (finalBit z = true ↔
          drawPrice coord x U V (#U+#V) 1 (Meter.tile c n) φ ≤ 16*denseBudget c 2 n)) := by
  intro d g
  obtain ⟨order, enum, data⟩ : ∃ order : List (E ⧸ L),
      order.Perm (selected L coord U φ).toList ∧
      (d.pass = true → Stream w b m p base (groupRows L U order)) := by
    by_cases h : d.pass = true
    · obtain ⟨order, enum, s⟩ := stream h
      exact ⟨order, enum, fun _ => s⟩
    · exact ⟨_, List.Perm.refl _, fun ok => (h ok).elim⟩
  have path := program_correct (d := d) r fit i data
  change Certificate w program m n (allowance d.pass b)
    (accessEnd d.pass p base (groupRows L U order).length)
    (programFuel d.pass n (groupRows L U order).length) (domain d.pass p)
    (Report d p (total n #V (groupRows L U order)) m) at path
  rw [total_selected V enum, groupRows_length enum] at path
  apply path.result
  intro z _ out
  refine ⟨out, ?_, ?_⟩
  · rw [out.toResult.agreement.1]
    exact d.pass_iff
  · rw [out.toResult.agreement.2]
    exact Meter.threshold_iff c coord x U V φ

#print axioms draw_counts
#print axioms draw_run
#print axioms draw_correct

end CVPRelease.TileCount
