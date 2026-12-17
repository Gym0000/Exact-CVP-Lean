import ExactCVP.ReleaseOrientRateHistory

/-!
# The public filtered arrays at the trial gate

The accounting here isolates the search contribution to the trial bill.
The direct, fallback and final charges remain available to their callers.
-/
namespace CVPRelease.OrientRate

open CVP.Parameters (Schedule Cost HasRate Fits gamma beta cold hot)
open LinftySVP.Algorithm (Program State)
open Spec (Basis Coeff cvpBits)
open JoinEnvelope (Trial History repetitions warmSize)
open Greedy (Tapes replay)

variable {m n l L : ℕ} {c : Schedule} {ρ δ : ℝ} {S Z : Program} {U A : Cost}
  {B : Basis m n} {t : Fin m → ℚ} {g : CVPBase.LLLState m n}
  {T : ℕ → ℕ} {us : List (Coeff n)} {rs : List (Trial n)}
  {x : Tapes n} {z : State}

theorem dataWidth_mono (le : l ≤ L) : dataWidth n l ≤ dataWidth n L := by
  have := InputBounds.W_mono le
  simp only [dataWidth,ResultBits.base,Nat.pow_eq]
  gcongr

/-- A public upper bound on the original input length suffices.
Only the explicit width and repetition polynomials need to be monotone. -/
theorem priced_le (hist : History g.basis t c S Z U T us rs)
    (h : InputBounds.Bounds B t S U g l) (ok : Regime.Valid c n)
    (le : l ≤ L) (K : ℕ) (A : Cost) : Priced g.basis t c Z K L A rs := by
  intro P r s base d p old host site
  have size : trials c n l ≤ trials c n L := Nat.mul_le_mul_right _ (InputBounds.W_mono le)
  apply grid (hist.length.le.trans ((count h c).trans size)) (fun i => (d i).schedule)
    _ p old host site
  intro i
  have w := (d i).inputs h ok hist.movement (hist.valid _ (List.get_mem _ i))
  have b := dataWidth_mono (n:=n) le
  exact ⟨w.rows.trans b,w.wire.trans b,w.digits.trans b,w.left,w.right⟩

/-- The actual register counts, including the factor four in word 125. -/
theorem resident_count (a : Positions.Ready c B t x us z) :
    (z.mem 132).toNat * ((z.mem 115).toNat * (z.mem 125).toNat) =
      repetitions (replay B x n).basis c := by
  have left := congrArg List.length a.low
  have right := congrArg List.length a.high
  simp only [Positions.firstList,Positions.secondList,List.length_map,List.length_range] at left right
  rw [left,right,a.samples.2.trials,Int.toNat_natCast]
  rfl

/-- An exact replacement rule inside the chronological bill, with all
other components unchanged. -/
theorem trial_bill (b : TrialFold.Fees) (d h N extra : ℕ) :
    TrialFold.bill {b with trial := b.trial + extra} d h N =
      TrialFold.bill b d h N + d*(h*N)*extra := by
  simp only [TrialFold.bill]
  ring

theorem resident_bill (a : Positions.Ready c B t x us z)
    (h : InputBounds.Bounds B t S U (replay B x n) l) (le : l ≤ L) (b : TrialFold.Fees)
    (Z : Program) (K : ℕ) (A : Cost) :
    let extra := fee c Z K dataWidth (gridWidth c dataWidth A) n L
    let d := (z.mem 132).toNat
    let u := (z.mem 115).toNat
    let N := (z.mem 125).toNat
    TrialFold.bill {b with trial := b.trial + extra} d u N ≤
      TrialFold.bill b d u N + gridFee c Z K dataWidth A n L := by
  intro extra d u N
  rw [trial_bill]
  have reps : d*(u*N) ≤ trials c n L :=
    (resident_count a).le.trans ((count h c).trans
      (Nat.mul_le_mul_right _ (InputBounds.W_mono le)))
  exact Nat.add_le_add_left (Nat.mul_le_mul_right extra reps) _

/-- Ready for use with the law in TrialGate.Pending. Every possible
result of the actual filtered walk has a priced chronological history. -/
theorem resident (ind : LinearIndependent ℚ B.col) (main : Regime.main c n = true)
    (hx : x ∈ (Greedy.history B (Driver.rounds n) S U n).support)
    (path : us ∈ (ForestInput.moving (replay B x n).basis RecPlan.fair
      (NetCall.service S U) c 4).support)
    (a : Positions.Ready c B t x us z) {y : Coeff n}
    (mem : y ∈ (Positions.walk (replay B x n).basis t z.mem c Z T).support)
    (le : (cvpBits B t).length ≤ L) (K : ℕ) (A : Cost) :
    let C := (replay B x n).basis
    ∃ rs, History C t c S Z U T us rs ∧
      (∃ front ∈ (FirstFold.seqP (JoinEnvelope.directTurns C t c us)).support,
        y = CleanList.choose C t (front ++ 0 :: rs.map Trial.answer)) ∧
      rs.length = (z.mem 132).toNat * ((z.mem 115).toNat * (z.mem 125).toNat) ∧
      Priced C t c Z K L A rs ∧
      ∀ b : TrialFold.Fees,
        let extra := fee c Z K dataWidth (gridWidth c dataWidth A) n L
        let d := (z.mem 132).toNat
        let u := (z.mem 115).toNat
        let N := (z.mem 125).toNat
        TrialFold.bill {b with trial := b.trial + extra} d u N ≤
          TrialFold.bill b d u N + gridFee c Z K dataWidth A n L := by
  intro C
  have hg : replay B x n ∈ (Greedy.law B (Driver.rounds n) S U).support :=
    (Greedy.mem_law_iff ..).mpr ⟨x,hx,rfl⟩
  have h := InputBounds.of_support ind t hg
  rw [a.law,StreamGate.walk,← GridOrder.order] at mem
  obtain ⟨rs,hist,result⟩ := JoinEnvelope.history_of_walk (Z:=Z) (T:=T) path mem
  exact ⟨rs,hist,result,hist.length.trans (resident_count a).symm,
    priced_le hist h (Regime.runs_iff.mp main) le K A,
    fun b => resident_bill a h le b Z K A⟩

#print axioms dataWidth_mono
#print axioms priced_le
#print axioms resident_count
#print axioms trial_bill
#print axioms resident_bill
#print axioms resident
end CVPRelease.OrientRate
