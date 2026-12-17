import ExactCVP.ReleaseOrientRateGrid

/-! # Resource bounds and physical realizations for every supported grid -/
namespace CVPRelease.OrientRate

open CVP.Parameters (Schedule Cost HasRate Fits gamma beta)
open LinftySVP.Algorithm (Program State)
open Spec (Basis Coeff cvpBits)
open OrientFork (Request read)
open JoinEnvelope (Trial History repetitions)
open CVPRelease.Flow (Exit)

variable {m n L K : ℕ} {c : Schedule} {ρ δ : ℝ} {S P Z : Program} {U A : Cost}
  {B C : Basis m n} {t : Fin m → ℚ} {g : CVPBase.LLLState m n}
  {T : ℕ → ℕ} {us : List (Coeff n)} {rs : List (Trial n)}

theorem count (h : InputBounds.Bounds B t S U g L) (c : Schedule) :
    repetitions g.basis c ≤ trials c n L := by
  rw [repetitions,← Nat.mul_assoc _ _ (GridSolve.blockSize c n * 4)]
  exact Nat.mul_le_mul_right _ (h.grid.pairs _ _)

variable {r : Fin rs.length → Request m n} {s : Fin rs.length → State}
  {base : Fin rs.length → ℕ}

/-- Specialize the numerical budget without assuming any solver contract
or any preparation of the data in memory. -/
theorem history (hist : History g.basis t c S Z U T us rs)
    (h : InputBounds.Bounds B t S U g L) (ok : Regime.Valid c n)
    (matchData : ∀ i, Matches (r i) g.basis t c (rs.get i))
    (p : Progress r base) (old : ∀ i, (base i).size ≤ A n L)
    (host : P.length.size ≤ A n L)
    (site : ∀ i, Guest.Placed P (s i).pc (OrientLink.program (s i).pc Z)) (K : ℕ) :
    Batch c dataWidth A P Z K L r s base :=
  grid (hist.length.le.trans (count h c)) (fun i => (matchData i).schedule)
    (fun i => (matchData i).inputs h ok hist.movement (hist.valid _ (List.get_mem _ i)))
    p old host site K

/-- Every recorded answer has a physical witness. The sums cover all
other supported choices of exits as well, even on unsuccessful trials. -/
theorem Batch.realize (batch : Batch c dataWidth A P Z K L r s base)
    (fit : Fits c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (hist : History C t c S Z U T us rs)
    (matchData : ∀ i, Matches (r i) C t c (rs.get i))
    (entry : ∀ i, Entry (r i) P Z (s i)) :
    ∃ μ : Fin rs.length → PMF (Exit (Coeff n)),
      (∀ i, Execution (r i) P Z T K (s i)
        (fee c Z K dataWidth (gridWidth c dataWidth A) n L) (G c dataWidth n L) (μ i)) ∧
      (∃ e : Fin rs.length → Exit (Coeff n), ∀ i, e i ∈ (μ i).support ∧
        read n (e i).state.mem = (rs.get i).answer) ∧
      ∀ e : Fin rs.length → Exit (Coeff n), (∀ i, e i ∈ (μ i).support) →
        (∑ i, (e i).ticks) ≤ gridFee c Z K dataWidth A n L ∧
        (∑ i, ((e i).state.time - (s i).time)) ≤ gridFee c Z K dataWidth A n L ∧
        (∑ i, (((e i).state.mem 225).toNat - (r i).F)) ≤ gridRoom c dataWidth n L := by
  have one (i) : ∃ μ, Execution (r i) P Z T K (s i)
      (fee c Z K dataWidth (gridWidth c dataWidth A) n L) (G c dataWidth n L) μ ∧
      ∃ e ∈ μ.support, read n e.state.mem = (rs.get i).answer := by
    have f : Fits (r i).c ρ δ := by rw [(matchData i).schedule]; exact fit
    have a := entry i
    obtain ⟨μ,stage,obs⟩ := OrientLink.search f calls rate a.raw a.high a.clean a.live a.placed
    have mem := (matchData i).support (hist.valid _ (List.get_mem _ i))
    rw [← obs] at mem
    exact ⟨μ,⟨batch.each i,batch.space i,stage,obs⟩,(PMF.mem_support_map_iff ..).mp mem⟩
  choose μ run e mem ans using one
  exact ⟨μ,run,⟨e,fun i => ⟨mem i,ans i⟩⟩,batch.actual run⟩

/-- Interface to a physical host. The history determines the list order
and length. Its addresses and states may depend on earlier returns. -/
def Priced (C : Basis m n) (t : Fin m → ℚ) (c : Schedule) (Z : Program)
    (K L : ℕ) (A : Cost) (rs : List (Trial n)) : Prop :=
  ∀ (P : Program) (r : Fin rs.length → Request m n)
    (s : Fin rs.length → State) (base : Fin rs.length → ℕ),
    (∀ i, Matches (r i) C t c (rs.get i)) →
    Progress r base → (∀ i, (base i).size ≤ A n L) → P.length.size ≤ A n L →
    (∀ i, Guest.Placed P (s i).pc (OrientLink.program (s i).pc Z)) →
    Batch c dataWidth A P Z K L r s base

theorem priced (hist : History g.basis t c S Z U T us rs)
    (h : InputBounds.Bounds B t S U g L) (ok : Regime.Valid c n) (K : ℕ) (A : Cost) :
    Priced g.basis t c Z K L A rs :=
  fun _ _ _ _ d p old host site => history hist h ok d p old host site K

/-- Recover all warm invocations from any supported public driver result.
The rates are uniform in the original problem dimensions, both solver
clocks, the host and all placements satisfying the stated bounds. -/
theorem original (fit : Fits c ρ δ) (ha : HasRate A 0) (Z : Program) (K : ℕ) :
    HasRate (gridFee c Z K dataWidth A) (1-gamma c+beta c) ∧
    HasRate (fun n L => (gridRoom c dataWidth n L).size) 0 ∧
    ∀ (S : Program) (U : Cost) (T : ℕ → ℕ) m n (B : Basis m n) (t : Fin m → ℚ) (z : Coeff n),
      let L := (cvpBits B t).length
      LinearIndependent ℚ B.col → Regime.main c n = true → z ∈ (Driver.law c S Z U T B t).support →
      ∃ g ∈ (Greedy.law B (Driver.rounds n) S U).support,
      ∃ us rs, History g.basis t c S Z U T us rs ∧
        (∃ front ∈ (FirstFold.seqP (JoinEnvelope.directTurns g.basis t c us)).support,
          z = Tiny.push g.change (CleanList.choose g.basis t (front ++ 0 :: rs.map Trial.answer))) ∧
        rs.length ≤ trials c n L ∧ Priced g.basis t c Z K L A rs := by
  refine ⟨gridFee_rate fit Z K dataWidth_rate ha,gridRoom_size_rate fit dataWidth_rate,?_⟩
  intro S U T m n B t z L ind main hz
  obtain ⟨g,hg,b,us,rs,hist,result⟩ := JoinEnvelope.history_of_driver ind main hz
  exact ⟨g,hg,us,rs,hist,result,hist.length.le.trans (count b c),
    priced hist b (Regime.runs_iff.mp main) K A⟩

#print axioms count
#print axioms history
#print axioms Batch.realize
#print axioms priced
#print axioms original
end CVPRelease.OrientRate
