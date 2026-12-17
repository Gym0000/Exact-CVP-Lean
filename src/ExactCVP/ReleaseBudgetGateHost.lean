import ExactCVP.ReleaseBudgetGatePlaced

/-!
# Calling the two gates around a separate group counter

The counter is caller text. Its specification applies only to successful
first returns. Its time is paid in addition to both gates and the branch.
-/

namespace CVPRelease.BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)

/-- The only path through the group counter continues to the second gate. -/
def withCounter (counter : Text) : Text :=
  .seq firstGate (.ifPos r[210] (.seq counter secondGate) (.atom (.const r[211] 0)))

theorem withCounter_clean {counter : Text} (clean : coinFree (lowered counter) = true) :
    coinFree (lowered (withCounter counter)) = true := by
  change (coinFree (lowered firstGate) &&
    ((coinFree (lowered counter) && coinFree (lowered secondGate)) && true)) = true
  rw [first_clean, clean, second_clean]
  rfl

variable {w : Window} {d : Request} {m u : Memory} {B t fuel : ℕ}
    {counter : Text} {E : Finset ℕ}

/-- It suffices for the counter to preserve the six words, first decision
and balance. It may change the pointer, the count, the old output and scratch. -/
def kept : Finset ℕ := rg 200 6 ∪ {210, 212}

theorem keep_ready (i : d.Ready m) (fr : SameOutside E m u) (sep : Disjoint E kept) :
    d.Ready u := by
  have same : ∀ a ∈ kept, u a = m a :=
    fun a ha => fr a (fun h => Finset.disjoint_left.mp sep h ha)
  exact ⟨⟨(same _ (by simp [kept])).trans i.n, (same _ (by simp [kept])).trans i.h,
    (same _ (by simp [kept])).trans i.q, (same _ (by simp [kept])).trans i.u,
    (same _ (by simp [kept])).trans i.v, (same _ (by simp [kept])).trans i.pairs⟩,
    (same _ (by simp [kept])).trans i.bit, (same _ (by simp [kept])).trans i.balance⟩

/-- Separate caller contract. No counter run is needed at all on rejection.
The output address can be chosen by the counter itself. -/
def Counts (w : Window) (counter : Text) (m : Memory) (d : Request)
    (B t fuel : ℕ) (E : Finset ℕ) : Prop :=
  d.pass = true → ∀ u, SameOutside firstWrites m u → d.Ready u →
    Runs w counter u fuel E (fun x => d.Ready x ∧ ∃ p, Measured w B x p t)

theorem counts_of_frame (sep : Disjoint E kept)
    (h : d.pass = true → ∀ u, SameOutside firstWrites m u → d.Ready u →
      Runs w counter u fuel E (fun x => ∃ p, Measured w B x p t)) :
    Counts w counter m d B t fuel E := by
  intro pass x fr ready
  exact (h pass x fr ready).result (fun _ fx out => ⟨keep_ready ready fx sep, out⟩)

/-- On rejection, the program containing the caller code has exactly the
same instruction bound and write set as the direct short circuit. -/
theorem withCounter_reject (r : Room w d.n B) (fit : d.Fits B) (i : d.AtInput m)
    (fail : d.pass = false) :
    Runs w (withCounter counter) m (firstTicks d.n+4) writes (d.Result t) := by
  apply (first_run r fit i).seq
  intro a _ ready
  have off : a 210 = 0 := by simp [ready.bit, fail]
  suffices h : Runs w (.ifPos r[210] (.seq counter secondGate) (.atom (.const r[211] 0)))
      a 4 secondWrites (fun y => y 211 = 0) by
    apply h.result
    intro y fr hy
    exact ⟨ready.frame fr, by simp [Request.answer_of_fail fail, hy]⟩
  apply takeFalse (k := 1) (r := r[210]) (by change ¬0 < a 210; omega)
    r.bank (Finset.mem_union_left _ scratch_ctl)
  · change bits (a 210) ≤ _
    rw [off]
    exact Nat.zero_le _
  · apply putBit r.bank (by simp) (show bits (0 : ℤ) ≤ 1 from Nat.zero_le _)
    simp [show ctl = 256 from rfl, Finsupp.update_apply]

/-- Same-run composition, including the conditional around the group counter.
Its own fuel is the only additional variable summand. -/
theorem withCounter_run (r : Room w d.n B) (fit : d.Fits B) (i : d.AtInput m)
    (measure : Counts w counter m d B t fuel E) :
    Runs w (withCounter counter) m (ticks d.n+1+fuel) (writes ∪ E) (d.Result t) := by
  cases pass : d.pass with
  | false =>
    apply pad (k := firstTicks d.n+4) _ (by unfold ticks secondTicks; omega)
    exact enlarge (withCounter_reject r fit i pass) Finset.subset_union_left
  | true =>
    have time : ticks d.n+1+fuel = firstTicks d.n + (1+(fuel+secondTicks d.n)) := by
      unfold ticks
      omega
    have domain : writes ∪ E = firstWrites ∪ (E ∪ secondWrites) := by
      rw [writes, Finset.union_assoc, Finset.union_comm secondWrites E]
    rw [time, domain]
    apply (first_run r fit i).seq
    intro a fr ready
    have on : a 210 = 1 := by simp [ready.bit, pass]
    apply takeTrue (r := r[210]) (by change 0 < a 210; omega) r.bank
    · change bits (a 210) ≤ _
      rw [on]
      exact r.small (x := 1) (by decide)
    · apply (measure pass a fr ready).seq
      rintro y _ ⟨after, p, c⟩
      exact second_run r fit after (fun _ => c)

#print axioms withCounter
#print axioms withCounter_run

end CVPRelease.BudgetGate
