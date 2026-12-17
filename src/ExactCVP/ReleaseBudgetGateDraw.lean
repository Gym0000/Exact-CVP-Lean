import ExactCVP.ReleaseBudgetGateAgreement

/-! Instantiation with the exact dense-branch counts in ReleaseMeter. -/

namespace CVPRelease.BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open CVP.Recombination Truncate Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
    {L : AddSubgroup E} {n : ℕ} {w : Window} {m : Memory} {B p : ℕ}

/-- Mathematical description of the words supplied by the host. -/
noncomputable def drawRequest (c : Schedule) (coord : L ≃+ (Fin n → ℤ))
    (x : E) (U V : Finset E) (φ : Draw (Nat.log 2 #U) n) : Request :=
  ⟨c, n, #U, #V, pairCount coord x U φ⟩

/-- Both tests on a measured draw. The host has to provide the aggregate
of the selected groups only on a successful first test. -/
theorem draw_run (c : Schedule) (coord : L ≃+ (Fin n → ℤ))
    (x : E) (U V : Finset E) (φ : Draw (Nat.log 2 #U) n)
    (r : Room w n B) (fit : (drawRequest c coord x U V φ).Fits B)
    (i : (drawRequest c coord x U V φ).AtInput m)
    (count : Meter.admitPairs c n #U #V (pairCount coord x U φ) = true →
      Measured w B m p (Meter.blocks coord U V φ)) :
    Runs w gate m (ticks n) writes (fun y =>
      Output (drawRequest c coord x U V φ) (Meter.blocks coord U V φ) m y ∧
      (pairBit y = true ↔ #U+#V+pairCount coord x U φ ≤ Meter.limit c n) ∧
      (finalBit y = true ↔
        drawPrice coord x U V (#U+#V) 1 (Meter.tile c n) φ ≤ 16*denseBudget c 2 n)) := by
  apply (gate_agreement r fit i count).result
  intro y _ out
  refine ⟨out, ?_, ?_⟩
  · rw [out.decisions.1]
    exact (drawRequest c coord x U V φ).pass_iff
  · rw [out.decisions.2]
    exact Meter.threshold_iff c coord x U V φ

/-- The same link when a host counter materializes the actual tile count
between the two tests. Its own specification is conditional on the first bit. -/
theorem draw_withCounter_run (c : Schedule) (coord : L ≃+ (Fin n → ℤ))
    (x : E) (U V : Finset E) (φ : Draw (Nat.log 2 #U) n)
    (r : Room w n B) (fit : (drawRequest c coord x U V φ).Fits B)
    (i : (drawRequest c coord x U V φ).AtInput m)
    {counter : Text} {fuel : ℕ} {domain : Finset ℕ}
    (measure : Counts w counter m (drawRequest c coord x U V φ) B
      (Meter.blocks coord U V φ) fuel domain) :
    Runs w (withCounter counter) m (ticks n+1+fuel) (writes ∪ domain) (fun y =>
      (drawRequest c coord x U V φ).Result (Meter.blocks coord U V φ) y ∧
      (finalBit y = true ↔
        drawPrice coord x U V (#U+#V) 1 (Meter.tile c n) φ ≤ 16*denseBudget c 2 n)) := by
  apply (withCounter_run r fit i measure).result
  intro y _ out
  refine ⟨out, ?_⟩
  rw [out.agreement.2]
  exact Meter.threshold_iff c coord x U V φ

#print axioms draw_run
#print axioms draw_withCounter_run

end CVPRelease.BudgetGate
