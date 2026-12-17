import ExactCVP.ReleaseRecursive
import ExactCVP.ReleaseForestBound
import ExactCVP.ReleaseRegime
import ExactCVP.ReleaseLevelBits
import ExactCVP.ReleaseForestCostObserve
import ExactCVP.ReleaseForestCostBoundary

/-!
# All-history cost of recursive projected forests

For an input with m columns, write r for m minus its first computed cut.
The largest auxiliary forest has rank r if r is positive. All forests
use the same original rank n, padding w and confidence b.

* `build_output` bounds every supported list and its length counter.
  `emit_cost` gives the exact conditional tape request using that list.
* `build_accounting` characterizes support by complete reports. Each
  report contains the true Projector schedule, a witnessed History,
  the counts in Inventory and the table lengths at adjacent returns.
  `run_build` gives these counts directly for the finite supplier.
* `observe` is an executable measurement variant. `erase_build` discards
  the observations in any lawful monad. `observed_build` identifies both
  the marginal law and the exact joint support. `capture_build` ties the
  slot measurements to the independent log of the actual tape supplier.
* `build_finite` gives a single sufficient tape length and bounds the
  number of different supported lists. `History.replay` also allows any
  unused suffix and prior log. `Call.peak_polynomial` gives a field-width
  alternative to the initial scan, for independent columns.
* `build_admissible` applies the first cut saving before summation.
  `Prices.work_cons` and `Prices.work_at_rank` allow arbitrary linear
  charges for the counted objects. One copy of the captured scores is
  charged per forest. The per-record factor uses their index width.

In particular, writing R(t) = 16 · 2^(t+5w) · (t+w+b+1), the total
generated record count is at most 2R(r) - 2R(0). The total requested
bits are at most that count times `unitBits n b H`. The scalar width H
can be computed entirely from the original input. No success event or
acceptance test appears among the premises. The inventory does not
price an implementation of storage, ticket search or deduplication.
-/

namespace CVPRelease.ForestCost

open CVP CVP.Parameters CVP.IntegerAveraging CVP.ListCard

variable {p m n b f d : ℕ}

/-- A bound on list length, cardinality without multiplicity, and the
binary length of the counter. This part requires no geometric premises,
even on singular inputs and at zero variance. -/
theorem build_output (A : Spec.Basis p m) (t : Fin p → ℚ) (v : ℚ) (n b : ℕ)
    {ys : List (Vec (m - (Projector.step A v n).cut.val))}
    (hy : ys ∈ (RecPlan.build RecPlan.fair n b A t v).support) :
    let r := m - (Projector.step A v n).cut.val
    let w := padding n
    ys.Nodup ∧ ys.toFinset.card = ys.length ∧
    ys.length ≤ 16 * 2 ^ (r + 5*w) * (r + w + b + 1) ∧
    ys.length < 2 ^ (r + 5*w + 4 + (r + w + b + 1).size) ∧
    ys.length.size ≤ r + 5*w + 4 + (r + w + b + 1).size := by
  let C : Call p := ⟨m, A, t, v⟩
  obtain ⟨_, h⟩ := history_of_support (C := C) (n := n) (b := b) (f := m+1) hy
  have hsize := h.length_bits
  rw [indexCap_eq] at hsize
  exact ⟨h.output.1, List.toFinset_card_of_nodup h.output.1, h.output.2.trans_eq (rows_eq ..),
    hsize⟩

/-- Conditional price of an emit on any supported child. The precise
ticket width uses the stored integer weights. The last inequality allows
any upper bound on the blank-key scan and retains the true cut size. -/
theorem emit_cost (C : Call p) (n b f : ℕ) (hp : 0 < C.variance)
    {xs : C.Output n} (hx : xs ∈ (C.eval RecPlan.fair n b f).support) :
    let k := C.cut n
    let a := indexCap n b (C.out n)
    let L := C.request n b xs
    let B := (C.reader n xs).bits
    let J := C.inner n + 1
    (List.ofFn (scores C.basis k C.target xs)).length = xs.length ∧
    xs.length ≤ rows n b (C.out n) ∧ xs.length.size ≤ a ∧
    C.ticketWidth n xs ≤ 2*a + n^3 + 3 ∧
    B = mark n k xs.length (C.ticketWidth n xs) (C.width n) ∧
    L = rows n b C.rank * (B + J * (2*J+1)) ∧
    ∀ H, C.width n ≤ H →
      L ≤ rows n b C.rank * (markCap n a k H + route J) := by
  obtain ⟨_, h⟩ := history_of_support hx
  have ht : C.ticketWidth n xs ≤ 2 * ScalarBounds.bits xs.length + n^3 + 3 :=
    ticket_le _ _ _ (variance_pos hp _ _) n xs
  have ha := bits_le h.output.2
  refine ⟨List.length_ofFn, h.output.2, h.length_bits.2,
    ht.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ha) _) _),
    C.reader_eq n xs, C.request_eq n b xs, ?_⟩
  intro H hw
  exact (C.request_eq n b xs).trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    ((C.reader_eq n xs).trans_le ((mark_le ht).trans (markCap_mono n ha le_rfl hw))) _))

/-- The report is available exactly on the support of the given public
program. Its bit cap has no external width parameter. -/
theorem build_accounting (A : Spec.Basis p m) (t : Fin p → ℚ) (v : ℚ)
    (hm : m ≤ n) (hp : 0 < v) (b : ℕ) :
    let C : Call p := ⟨m, A, t, v⟩
    let r := m - (Projector.step A v n).cut.val
    let H := widthBudget n r C.inputBits
    ∀ ys, ys ∈ (RecPlan.build RecPlan.fair n b A t v).support ↔
      ∃ ss, Report C n b H ys ss := by
  intro C r H ys
  exact report_iff (C := C) (n := n) (b := b) hm hp (C.peak_input hm hp _)

/-- Equality of the marginal PMF and a report for exactly the joint
atoms of the measured computation. H may be an external upper bound or
the computed value from Call.peak_input. -/
theorem observed_build (C : Call p) (n b H : ℕ) (hm : C.rank ≤ n) (hp : 0 < C.variance)
    (hw : Call.peak n (C.rank+1) C ≤ H) :
    let μ := observe RecPlan.fair n b (C.rank+1) C
    μ.map Prod.fst = RecPlan.build RecPlan.fair n b C.basis C.target C.variance ∧
      ∀ ys ss, (ys, ss) ∈ μ.support ↔ Report C n b H ys ss := by
  refine ⟨erase_build RecPlan.fair n b C, fun _ _ => ?_⟩
  exact observed_iff.trans ⟨fun h => h.report hm hp hw, Report.history⟩

/-- Run the observer with the finite state supplier. Erasure preserves
the remaining tape and the exact log, including any previous entries.
The common length condition suffices to rule out short reads. -/
theorem capture_build (C : Call p) (n b : ℕ) (hm : C.rank ≤ n) (hp : 0 < C.variance)
    (tape : List Bool) (prior : List ℕ) :
    let H := widthBudget n (C.out n) C.inputBits
    let z := observe capture n b (C.rank+1) C (tape, prior)
    let ss := z.1.2
    (z.1.1, z.2) = RecPlan.build capture n b C.basis C.target C.variance (tape, prior) ∧
    Report C n b H z.1.1 ss ∧
    z.2 = (tape.drop (total Slot.fresh ss), ss.map Slot.fresh ++ prior) ∧
    (tapeBudget n b H (C.out n) ≤ tape.length →
      z.2.1.length + total Slot.fresh ss = tape.length) := by
  intro H z ss
  obtain ⟨h, state⟩ := observe_capture n b (C.rank+1) C tape prior
  have report := h.report hm hp (C.peak_input hm hp _)
  refine ⟨congrFun (erase_build capture n b C) (tape, prior), report, state, ?_⟩
  intro len
  have hz : z.2.1 = tape.drop (total Slot.fresh ss) := congrArg Prod.fst state
  rw [hz, List.length_drop]
  exact Nat.sub_add_cancel (report.inventory.tape_budget.trans len)

/-- Every supported output is realized on a tape of the stated common
length. All such tapes realize supported outputs. The cardinality here
counts whole lists, including their order. -/
theorem build_finite (A : Spec.Basis p m) (t : Fin p → ℚ) (v : ℚ)
    (hm : m ≤ n) (hp : 0 < v) (b : ℕ) :
    let C : Call p := ⟨m, A, t, v⟩
    let r := m - (Projector.step A v n).cut.val
    let H := widthBudget n r C.inputBits
    let K := tapeBudget n b H r
    let S := (RecPlan.build RecPlan.fair n b A t v).support
    S = Set.range (C.flat n b (m+1) K) ∧ S.Finite ∧ S.ncard ≤ 2^K ∧
      K.size ≤ indexCap n b r + 1 + (unitBits n b H).size := by
  intro C r H K S
  have hw : Call.peak n (m+1) C ≤ H := C.peak_input hm hp _
  obtain ⟨fin, card⟩ := support_card C n b (m+1) H r hm hp hw le_rfl
  exact ⟨support_range C n b (m+1) H r hm hp hw le_rfl, fin, card, tapeBudget_size ..⟩

/-- Concrete public build at an admissible initial scale. All charges
retain the saving from the first cut. The general case also permits
smaller subsequent drops, including a single column at a time. -/
theorem build_admissible (A : Spec.Basis p m) (t : Fin p → ℚ) (v : ℚ)
    (ready : Projector.Ready A n)
    (ad : Grid.Admissible (groupOf A) d (Real.sqrt v)) (b : ℕ) :
    let C : Call p := ⟨m, A, t, v⟩
    let r := m - (Projector.step A v n).cut.val
    let H := widthBudget n r C.inputBits
    let T := m - 16*d
    let R := 32 * 2 ^ (T + 5 * padding n) * (T + padding n + b + 1)
    16*d ≤ (Projector.step A v n).cut.val ∧ r ≤ T ∧ r ≤ n - 16*d ∧
    ∀ ys ∈ (RecPlan.build RecPlan.fair n b A t v).support,
      ∃ ss, Report C n b H ys ss ∧ ss.length ≤ T ∧
        ys.length.size ≤ indexCap n b T ∧
        total Slot.captured ss ≤ rows n b T ∧
        total Slot.raw ss ≤ R ∧ total Slot.records ss ≤ R ∧
        total Slot.fresh ss ≤ R * unitBits n b H ∧
        ∀ P : Prices, P.work n ss ≤ (T+1) * P.call + R * P.unit n b H := by
  intro C r H T R
  obtain ⟨hp, hk, _, hr, hn⟩ := admissible C ready ad
  refine ⟨hk, hr, hn, ?_⟩
  intro ys hy
  obtain ⟨ss, report⟩ := (build_accounting A t v ready.budget hp b ys).mp hy
  obtain ⟨_, size, count, _, cap, raw, records, bits⟩ := report.at_rank hr
  exact ⟨ss, report, count, size, cap, raw, records.trans (recordBudget_le ..),
    bits.trans (tapeBudget_le ..), fun P => P.work_at_rank report.inventory hr⟩

-- Program dependencies and the public declarations.
#print axioms Call.cut
#print axioms Call.out
#print axioms Call.inner
#print axioms Call.scale
#print axioms Call.reps
#print axioms Call.reader
#print axioms Call.request
#print axioms Call.result
#print axioms Call.slot
#print axioms Call.eval
#print axioms capture
#print axioms Call.run
#print axioms Call.flat
#print axioms RecPlan.emit
#print axioms RecPlan.grow
#print axioms RecPlan.build
#print axioms build_output
#print axioms emit_cost
#print axioms build_accounting
#print axioms observe
#print axioms erase_build
#print axioms observed_build
#print axioms capture_build
#print axioms build_finite
#print axioms build_admissible

end CVPRelease.ForestCost
