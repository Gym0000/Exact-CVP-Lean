import ExactCVP.ReleaseListReturn
import ExactCVP.ReleaseForestCost
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseMovesBudget
import ExactCVP.ReleaseFinishRateBoundary

/-!
# Price and address growth of the 683-instruction list return

* `release` uses the original rational wire, two incoming row widths,
  the bit lengths of the incoming ports and the counts R and K. Its
  polynomial has degree at most eight. `price_of_widths` permits external
  bounds on the wire and coordinates.
* `nextFree_bound` and `Batch.cursor` charge the exact additive reservation.
  `batch_rate` gives a single rate-zero width for every prefix from a
  bound on the sum of the actual multiplicities.
* `polynomial_rate`, `rates` and `cost_rate` handle independent uniform
  rates. `direct` and `warm` instantiate the field bounds on supported
  grid inputs. `schedule_rate` includes both targets and all repetitions.
* `execute` uses ListReturn.execute. `placed` also permits dirty old memory.
  `Path.library` and `Path.prefixes` give the Text contracts, while
  `Path.writes` covers the entire linked host interval, including the
  resident correction loop. `relocated` constructs entry witnesses.
* `physical_schedule` totals actual fuel and RAM time for a family of
  placements. Work between invocations, including input preparation,
  is outside that sum.
-/

namespace CVPRelease.FinishRate

open Spec (Basis Coeff cvpBits)
open CVP.Parameters (Cost Schedule HasRate)
open LinftySVP.Algorithm (Program State)
open CorrSpace (Plan)

private def DegreeBound (f : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ P : Polynomial ℕ, P.natDegree ≤ d ∧ ∀ x, P.eval x = f x

private theorem constant (a : ℕ) : DegreeBound (fun _ => a) 0 :=
  ⟨Polynomial.C a, by simp, fun _ => Polynomial.eval_C⟩

private theorem DegreeBound.plus {f g : ℕ → ℕ} {d e : ℕ}
    (hf : DegreeBound f d) (hg : DegreeBound g e) :
    DegreeBound (fun x => f x + g x) (max d e) := by
  obtain ⟨P,dp,ep⟩ := hf
  obtain ⟨Q,dq,eq⟩ := hg
  exact ⟨P+Q, (Polynomial.natDegree_add_le P Q).trans (max_le_max dp dq),
    fun x => by rw [Polynomial.eval_add,ep,eq]⟩

private theorem DegreeBound.times {f g : ℕ → ℕ} {d e : ℕ}
    (hf : DegreeBound f d) (hg : DegreeBound g e) :
    DegreeBound (fun x => f x * g x) (d+e) := by
  obtain ⟨P,dp,ep⟩ := hf
  obtain ⟨Q,dq,eq⟩ := hg
  exact ⟨P*Q, Polynomial.natDegree_mul_le.trans (Nat.add_le_add dp dq),
    fun x => by rw [Polynomial.eval_mul,ep,eq]⟩

/-- A univariate polynomial over the naturals evaluated at the sum of
the input parameters. This certificate is independent of HasRate. -/
theorem unit_polynomial :
    ∃ P : Polynomial ℕ, P.natDegree ≤ 8 ∧ ∀ x, P.eval x = unit x := by
  have x : DegreeBound (fun y => y) 1 :=
    ⟨Polynomial.X,by simp,fun _ => Polynomial.eval_X⟩
  have a := ((constant 50).times x).plus (constant 80)
  have cleared := x.plus ((constant 1).plus (x.times
    (x.plus ((constant 1).plus (x.times x)))))
  have w := ((constant 16).times (a.plus (constant 1))).plus
    ((constant 3).times ((cleared.plus (x.plus a)).plus (constant 2)))
  have ws := w.plus (constant 1)
  have price := ((constant 28).plus ((constant 3).times w)).plus (ws.times ws)
  have copy := (constant 45).plus ((constant 8).times (((x.times x).plus x).plus x))
  have pass := (((constant 35).times x).plus
    (x.times (((constant 9).times x).plus (constant 16)))).plus (constant 182)
  have clean := ((constant 228).plus ((constant 52).times x)).plus
    (x.times (((constant 10).times x).plus (constant 17)))
  exact (((copy.plus (constant 2)).plus pass).plus clean).times price

/-- No entry or support conditions are needed. The numerical power
2^n occurs in cells only. No output measurement enters the price. -/
theorem release {m n : ℕ} (p : Plan) (A : Basis m n) (t : Fin m → ℚ)
    (us raw : List (Coeff n)) (a d : ℕ) (b q : ℤ) (pc : ℕ) :
    let R := raw.length
    let K := us.length
    let u := (CleanList.survivors A t us raw p.cap).length
    let endAt := CleanSetup.nextFree (ListReturn.layout p A t us raw a d b q) u n
    ListReturn.price p A t us raw a d b q pc ≤
      (R+1)*(K+1)*(p.cap+1) * polynomial m n (cvpBits A t).length (rowWidth raw)
        (rowWidth us) R.size K.size p.matrix.size p.target.size p.roots.size p.moves.size
        p.free.size pc.size p.cap.size a.size d.size b.natAbs.size q.natAbs.size ∧
    endAt = p.free + cells m n R K u ∧
    endAt ≤ p.free + cells m n R K R ∧
    endAt.size ≤ max p.free.size (3*m + 8*n + 2*R.size + 3*K.size + 29) + 1 := by
  intro R K u endAt
  refine ⟨?_,nextFree_bound ..⟩
  simpa only [cost,envelope,count,InputBounds.publicLength_eq,Moves.bits_eq] using
    price_le p A t us raw a d b q pc

variable {F : ℕ → ℕ → Call} {ρ κ γ : ℝ}

/-- The price and true endpoint width together. Only the three
multiplicities may have positive exponential rates. -/
theorem rates (h : Parameters F)
    (hr : HasRate (fun n L => (F n L).R) ρ) (hk : HasRate (fun n L => (F n L).K) κ)
    (hc : HasRate (fun n L => (F n L).p.cap) γ) (r : 0 ≤ ρ) (k : 0 ≤ κ) (c : 0 ≤ γ) :
    HasRate (fun n L => (F n L).price) (ρ+κ+γ) ∧
    HasRate (fun n L => (F n L).endAt.size) 0 :=
  ⟨price_rate h hr hk hc r k c,endAt_rate h.rows h.cols (size_rate hr) (size_rate hk) h.free⟩

/-- Even the executable bound including all the old pointers has the
same rate. Here the four old array bases are controlled by the layout. -/
theorem cost_rate (h : Parameters F)
    (layout : ∀ n L, let x := F n L
      CorrSpace.Bounds x.p x.m x.n x.K x.R)
    (hr : HasRate (fun n L => (F n L).R) ρ) (hk : HasRate (fun n L => (F n L).K) κ)
    (hc : HasRate (fun n L => (F n L).p.cap) γ) (r : 0 ≤ ρ) (k : 0 ≤ κ) (c : 0 ≤ γ) :
    HasRate (fun n L => let x := F n L
      cost x.p x.A x.t x.us x.raw x.a x.d x.b x.q x.pc) (ρ+κ+γ) := by
  have ptr (f : Plan → ℕ) (lo : ∀ n L, f (F n L).p ≤ (F n L).p.free) :
      HasRate (fun n L => (f (F n L).p).size) 0 :=
    h.free.mono fun n L => Nat.size_le_size (lo n L)
  have unitRate := polynomial_rate h.rows h.cols h.wire h.roots h.moves (size_rate hr)
    (size_rate hk)
    (ptr Plan.matrix fun n L => (Nat.le_add_right ..).trans (layout n L).matrixEnd)
    (ptr Plan.target fun n L => (Nat.le_add_right ..).trans (layout n L).targetEnd)
    (ptr Plan.roots fun n L => (Nat.le_add_right ..).trans (layout n L).rootsEnd)
    (ptr Plan.moves fun n L => (Nat.le_add_right ..).trans (layout n L).movesEnd)
    h.free h.pc (size_rate hc) h.a h.d h.b h.q
  simp only [cost,envelope,InputBounds.publicLength_eq,Moves.bits_eq]
  exact LinkRate.mul_zero_rate (count_rate hr hk hc r k c) unitRate

/-- The exact placed runs have a common time and fuel budget, even if
their entry clocks, continuations and old workspaces differ. -/
theorem physical_schedule {sch : Schedule} {n L P f g N : ℕ} {s : ℕ → Call} {cursor : ℕ → ℕ}
    (h : ScheduleRun sch n L P f g s cursor N)
    (H : ℕ → Program) (x : ℕ → State) (r : ℕ → ℚ)
    (ready : ∀ i < N, Ready (s i) (r i) (x i))
    (here : ∀ i < N, Guest.Placed (H i) (x i).pc (ListReturn.program (x i).pc)) :
    let w := scheduleBits sch n L P f g.size
    let B := schedulePrice sch n L P f g.size
    ∃ (z : ℕ → State) (k : ℕ → ℕ),
      (∀ i < N, Placed (s i) (r i) (H i) (x i) (z i) (k i) ((s i).weight * unit w) ∧
        ((z i).mem 248).toNat.size ≤ w) ∧
      (∑ i ∈ Finset.range N, k i) ≤ B ∧
      (∑ i ∈ Finset.range N, ((z i).time - (x i).time)) ≤ B ∧
      ∀ j ≤ N, (cursor j).size ≤ w := by
  intro w B
  have all (i : ℕ) : ∃ z k, i < N →
      Placed (s i) (r i) (H i) (x i) z k ((s i).weight * unit w) ∧
      (z.mem 248).toNat.size ≤ w := by
    by_cases hi : i < N
    · obtain ⟨z,k,e⟩ := h.place hi (ready i hi) (here i hi)
      exact ⟨z,k,fun _ => e⟩
    · exact ⟨x i,0,fun lt => (hi lt).elim⟩
  choose z k spec using all
  have paid : (∑ i ∈ Finset.range N, (s i).weight * unit w) ≤ B := by
    rw [← Finset.sum_mul, ← total_eq]
    exact h.bounds.2.1
  refine ⟨z,k,spec,?_,?_,h.bounds.2.2.1⟩
  · exact (Finset.sum_le_sum fun i hi => (spec i (Finset.mem_range.mp hi)).1.fuel).trans paid
  · refine (Finset.sum_le_sum fun i hi => ?_).trans paid
    have := (spec i (Finset.mem_range.mp hi)).1.elapsed
    omega

-- Fixed physical code and executable cost and address formulas.
#print axioms CorrSpace.spaceText
#print axioms CorrectionLoop.save
#print axioms CorrPass.prepText
#print axioms CorrBatch.program
#print axioms CleanSetup.text
#print axioms ListReturn.program
#print axioms ListReturn.length
#print axioms cost
#print axioms polynomial
#print axioms cells
#print axioms cellBits
#print axioms total
#print axioms scheduleBits
#print axioms schedulePrice

-- Main numerical, rate and physical statements.
#print axioms release
#print axioms unit_polynomial
#print axioms price_of_widths
#print axioms polynomial_rate
#print axioms rates
#print axioms cost_rate
#print axioms batch_rate
#print axioms execute
#print axioms placed
#print axioms relocated
#print axioms issued
#print axioms schedule_rate
#print axioms physical_schedule

end CVPRelease.FinishRate
