import ExactCVP.ReleaseKernelFeeGrid

/-!
# Specialization to original inputs and both warm orientations

The warm history supplies the actual number of dense requests, their
list lengths and the width of every signed input. Host placement and
storage of those arguments remain the caller's responsibility.
-/

namespace CVPRelease.KernelFee

open CVP.Parameters (Schedule Cost HasRate Fits gamma beta)
open LinftySVP.Algorithm (Program State WellFormed)
open GroupGate (Data Input)
open GroupKernel (price program funds finish)
open Spec (Basis Coeff cvpBits)
open JoinEnvelope (WarmInput warmSize signed History Trial Request requests)
open LinkRate (rank_rate length_rate addressBits_rate)

variable {m n L K : ℕ} {c : Schedule} {ρ δ : ℝ} {S Z P : Program} {U F : Cost}
  {T : ℕ → ℕ} {A : Basis m n} {t : Fin m → ℚ} {g : CVPBase.LLLState m n}
  {us : List (Coeff n)} {rs : List (Trial n)}

/-- A data bound independent of any host program or memory address. -/
def dataWidth (c : Schedule) : Cost := fun n L =>
  L + n + signed n L + ShortBits.width (warmSize c n L)

theorem dataWidth_rate (fit : Fits c ρ δ) : HasRate (dataWidth c) 0 := by
  unfold dataWidth
  simp only [ShortBits.width_eq]
  exact ((length_rate.add rank_rate).add JoinEnvelope.signed_rate).add
    (addressBits_rate (JoinEnvelope.warmSize_rate fit))

theorem warm_ready {D : Data m n} {s : State} (src : WarmInput g.basis t c S U D)
    (h : InputBounds.Bounds A t S U g L) (ok : Regime.Valid c n) (input : Input D s.mem) :
    Ready c L (dataWidth c n L) (signed n L) D s := by
  obtain ⟨first,second⟩ := src.lengths L
  have hu := Nat.size_le_size first
  have hv := Nat.size_le_size second
  have hm := h.original.rows
  simp only [dataWidth, ShortBits.width_eq]
  exact ⟨⟨by omega,by omega,by omega,by omega⟩,by omega,src.schedule,first,second,
    input,src.incoming h ok⟩

theorem history (hist : History g.basis t c S Z U T us rs)
    (h : InputBounds.Bounds A t S U g L) (ok : Regime.Valid c n)
    (D : Fin (requests t c rs).length → Data m n)
    (s : Fin (requests t c rs).length → State) (base : Fin (requests t c rs).length → ℕ)
    (matchData : ∀ i, ((requests t c rs).get i).Matches g.basis t c (D i))
    (input : ∀ i, Input (D i) (s i).mem)
    (site : ∀ i, Guest.Placed P (s i).pc (program (s i).pc Z))
    (q : Progress D (fun _ => signed n L) base)
    (outside : ∀ i, (base i).size ≤ F n L) (K : ℕ) :
    Batch c (dataWidth c) F P Z K L D s (fun _ => signed n L) base := by
  apply grid (hist.count.trans (JoinEnvelope.repetitions_le h c)) _ site q outside
  intro i
  have event := hist.request (List.get_mem (requests t c rs) i)
  exact warm_ready (event.2.2.2 (D i) (matchData i)) h ok (input i)

/-- From any supported driver output, recover an ordered request list
whose full orientation prices satisfy the grid estimate. This does not
charge other code in the surrounding driver. -/
theorem original (fit : Fits c ρ δ) (hf : HasRate F 0) (P S Z : Program)
    (K : ℕ) (U : Cost) (T : ℕ → ℕ) :
    HasRate (gridFee c Z K (gridWidth c (dataWidth c) F P.length)) (1 - gamma c + beta c) ∧
    HasRate (fun n L => (gridRoom c (dataWidth c) n L).size) 0 ∧
    ∀ m n (A : Basis m n) (t : Fin m → ℚ) (z : Coeff n),
      let L := (cvpBits A t).length
      LinearIndependent ℚ A.col → Regime.main c n = true → z ∈ (Driver.law c S Z U T A t).support →
      ∃ g ∈ (Greedy.law A (Driver.rounds n) S U).support,
      ∃ us rs, History g.basis t c S Z U T us rs ∧
        (∃ front ∈ (FirstFold.seqP (JoinEnvelope.directTurns g.basis t c us)).support,
          z = Tiny.push g.change (CleanList.choose g.basis t (front ++ 0 :: rs.map Trial.answer))) ∧
        (requests t c rs).length ≤ JoinEnvelope.calls c n L ∧
        ∀ (D : Fin (requests t c rs).length → Data m n)
          (s : Fin (requests t c rs).length → State) (base : Fin (requests t c rs).length → ℕ),
          (∀ i, ((requests t c rs).get i).Matches g.basis t c (D i)) →
          (∀ i, Input (D i) (s i).mem) →
          (∀ i, Guest.Placed P (s i).pc (program (s i).pc Z)) →
          Progress D (fun _ => signed n L) base → (∀ i, (base i).size ≤ F n L) →
          Batch c (dataWidth c) F P Z K L D s (fun _ => signed n L) base := by
  have data := dataWidth_rate fit
  refine ⟨propagated_rate fit data hf P Z K,gridRoom_size_rate fit data,?_⟩
  intro m n A t z L ind main hz
  obtain ⟨g,hg,h,us,rs,hist,result⟩ := JoinEnvelope.history_of_driver ind main hz
  refine ⟨g,hg,us,rs,hist,result,hist.count.trans (JoinEnvelope.repetitions_le h c),?_⟩
  intro D s base matchesData input site q outside
  exact history hist h (Regime.runs_iff.mp main) D s base matchesData input site q outside K

section Physical

variable {k : ℕ} {B : Cost} {D : Fin k → Data m n} {s : Fin k → State}
  {w base : Fin k → ℕ} {qs : Fin k → Request m n}

/-- Given the original full entry contracts, realize the recorded replies
on the unchanged kernel. The sums apply to every choice of supported
exits, even choices with different answers from the recorded ones. -/
theorem Batch.realize (batch : Batch c B F P Z K L D s w base)
    (fit : Fits c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (matchData : ∀ i, (qs i).Matches A t c (D i))
    (support : ∀ i, (qs i).Supported A t c Z T)
    (src : ∀ i, ∃ target, GroupVisit.Source (D i) A t (qs i).first (qs i).second (s i)
      (funds (D i) Z K (w i) (s i).pc) target (w i))
    (live : ∀ i, (s i).halted = false) (wf : ∀ i, WellFormed (s i))
    (site : ∀ i, Guest.Placed P (s i).pc (program (s i).pc Z)) :
    let cap := gridFee c Z K (gridWidth c B F P.length) n L
    ∃ μ : Fin k → PMF (Flow.Exit (Option (Coeff n))),
      (∀ i, FlagImage.Stage P (s i) (price (D i) P Z (s i) K (w i))
        (DenseCoeff.law c A t (qs i).first (qs i).second (qs i).shift (qs i).xs (qs i).ys Z T)
        (GroupState.Result (D i) (s i) (finish (s i).pc Z) (funds (D i) Z K (w i) (s i).pc))
        (μ i)) ∧
      (∃ y : Fin k → Flow.Exit (Option (Coeff n)), ∀ i, y i ∈ (μ i).support ∧
        GroupEngine.read n (y i).state.mem = (qs i).reply) ∧
      ∀ y : Fin k → Flow.Exit (Option (Coeff n)), (∀ i, y i ∈ (μ i).support) →
        (∑ i, (y i).ticks) ≤ cap ∧ (∑ i, ((y i).state.time - (s i).time)) ≤ cap ∧
        (∑ i, (((y i).state.mem 173).toNat - (D i).p)) ≤ gridRoom c B n L := by
  intro cap
  have one (i : Fin k) :
      ∃ μ, FlagImage.Stage P (s i) (price (D i) P Z (s i) K (w i))
        (DenseCoeff.law c A t (qs i).first (qs i).second (qs i).shift (qs i).xs (qs i).ys Z T)
        (GroupState.Result (D i) (s i) (finish (s i).pc Z) (funds (D i) Z K (w i) (s i).pc)) μ ∧
        ∃ y ∈ μ.support, GroupEngine.read n y.state.mem = (qs i).reply := by
    obtain ⟨hc,hs,hx,hy,_⟩ := matchData i
    obtain ⟨_,entry⟩ := src i
    have fit' : Fits (D i).c ρ δ := hc.symm ▸ fit
    obtain ⟨μ,stage,observed⟩ := GroupKernel.execute fit' calls rate entry (live i) (wf i) (site i)
    rw [hc,hs,hx,hy] at stage observed
    refine ⟨μ,stage,(PMF.mem_support_map_iff ..).mp ?_⟩
    rw [observed]
    exact support i
  choose μ stage y member reply using one
  refine ⟨μ,stage,⟨y,fun i => ⟨member i,reply i⟩⟩,?_⟩
  intro u hu
  exact batch.actual (ticks := fun i => (u i).ticks) (z := fun i => (u i).state)
    (x := fun i => (u i).value) (fun i => (stage i).segment.bounded _ (hu i))
    (fun i => ((stage i).post _ (hu i)).2) (fun i => ((stage i).post _ (hu i)).1)

end Physical

#print axioms dataWidth
#print axioms dataWidth_rate
#print axioms warm_ready
#print axioms history
#print axioms original
#print axioms Batch.realize

end CVPRelease.KernelFee
