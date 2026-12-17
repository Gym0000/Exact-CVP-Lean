import ExactCVP.ReleaseForestCostTape
import ExactCVP.ReleaseForestCostSums
import ExactCVP.ReleaseForestCostWidth

/-!
# Uniform finite tape for the adaptive forest

Different successful, unsuccessful and truncated histories may consume
different numbers of bits. With the common budget, every supported output
occurs on some tape and every tape has a supported output. Equality here
is of sets of outputs. It requires no lower bound on any event probability.
-/

namespace CVPRelease.ForestCost

open CVP CVP.IntegerAveraging

variable {p n b f r H : ℕ} {C : Call p} {ys : C.Output n} {ss : List Slot}

/-- Every fuel setting admits the same bound. This version accepts an
external cap for the maximum scan on the actual successors. -/
theorem History.tape_le (h : History n b f C ys ss)
    (hm : C.rank ≤ n) (hp : 0 < C.variance) (hw : Call.peak n f C ≤ H) (hr : C.out n ≤ r) :
    total Slot.fresh ss ≤ tapeBudget n b H r := by
  obtain ⟨_, _, link, _⟩ := h.ledger hm hp hw
  exact link.tape_budget.trans (tapeBudget_mono n b H hr)

/-- The length log itself is exact, even with earlier reservations on the
stack. On a sufficiently long source the suffix length witnesses that
the supplier never had to extend a short request. -/
theorem run_bound (C : Call p) (n b f H r : ℕ)
    (hm : C.rank ≤ n) (hp : 0 < C.variance) (hw : Call.peak n f C ≤ H) (hr : C.out n ≤ r)
    (tape : List Bool) (prior : List ℕ) (hl : tapeBudget n b H r ≤ tape.length) :
    let z := C.run n b f tape prior
    ∃ ss, History n b f C z.1 ss ∧ total Slot.fresh ss ≤ tapeBudget n b H r ∧
      z.2.1 = tape.drop (total Slot.fresh ss) ∧ z.2.2 = ss.map Slot.fresh ++ prior ∧
      z.2.1.length + total Slot.fresh ss = tape.length := by
  obtain ⟨logs, h, eq⟩ := run_history C n b f tape prior
  have hb := h.tape_le hm hp hw hr
  intro z
  refine ⟨logs, h, hb, congrArg Prod.fst eq, congrArg Prod.snd eq, ?_⟩
  unfold z
  rw [eq]
  exact (congrArg (· + total Slot.fresh logs) List.length_drop).trans
    (Nat.sub_add_cancel (hb.trans hl))

/-- One possible common-length implementation, with the unused tail
discarded after the actual adaptive reader finishes. -/
def Call.flat (C : Call p) (n b f K : ℕ) (x : Front.Bits K) : C.Output n :=
  (C.run n b f (List.ofFn x) []).1

theorem flat_support (C : Call p) (n b f K : ℕ) (x : Front.Bits K) :
    C.flat n b f K x ∈ (C.eval RecPlan.fair n b f).support := by
  obtain ⟨_, h, _⟩ := run_history C n b f (List.ofFn x) []
  exact h.support

theorem support_range (C : Call p) (n b f H r : ℕ)
    (hm : C.rank ≤ n) (hp : 0 < C.variance) (hw : Call.peak n f C ≤ H) (hr : C.out n ≤ r) :
    (C.eval RecPlan.fair n b f).support =
      Set.range (C.flat n b f (tapeBudget n b H r)) := by
  ext zs
  constructor
  · intro hz
    obtain ⟨_, h⟩ := history_of_support hz
    obtain ⟨x, hx⟩ := h.padded (h.tape_le hm hp hw hr)
    exact ⟨x, congrArg Prod.fst hx⟩
  · rintro ⟨x, rfl⟩
    exact flat_support C n b f _ x

theorem support_card (C : Call p) (n b f H r : ℕ)
    (hm : C.rank ≤ n) (hp : 0 < C.variance) (hw : Call.peak n f C ≤ H) (hr : C.out n ≤ r) :
    let S := (C.eval RecPlan.fair n b f).support
    S.Finite ∧ S.ncard ≤ 2 ^ tapeBudget n b H r := by
  rw [support_range C n b f H r hm hp hw hr]
  refine ⟨Set.finite_range _, ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le (Set.finite_univ)).trans_eq ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool]

/-- Uniform accounting for every tape at build fuel. -/
theorem run_build (C : Call p) (n b H : ℕ) (hm : C.rank ≤ n) (hp : 0 < C.variance)
    (hw : Call.peak n (C.rank+1) C ≤ H) (tape : List Bool) (prior : List ℕ) :
    let z := RecPlan.build capture n b C.basis C.target C.variance (tape, prior)
    ∃ ss, History n b (C.rank+1) C z.1 ss ∧ Inventory n b H (C.out n) z.1.length ss ∧
      z.2 = (tape.drop (total Slot.fresh ss), ss.map Slot.fresh ++ prior) ∧
      z.1 ∈ (RecPlan.build RecPlan.fair n b C.basis C.target C.variance).support := by
  obtain ⟨logs, h, eq⟩ := run_history C n b (C.rank+1) tape prior
  exact ⟨logs, h, (h.complete hm hp hw (Nat.lt_succ_of_le (C.out_le n))).inventory, eq, h.support⟩

#print axioms Call.flat
#print axioms History.tape_le
#print axioms run_bound
#print axioms flat_support
#print axioms support_range
#print axioms support_card
#print axioms run_build

end CVPRelease.ForestCost
