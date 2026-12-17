import ExactCVP.ReleaseOrientRateRun

/-!
# Supported public trials

The bounds below include the sparse trials and use the input length
before changing basis. There is no condition on either optional reply.
-/
namespace CVPRelease.OrientRate

open CVP.Parameters (Schedule Cost HasRate Fits gamma hot)
open LinftySVP.Algorithm (Program State)
open Spec (Basis Coeff cvpBits)
open OrientFork (Request listBits)
open JoinEnvelope (Trial History warmSize warm_coefficients warm_length)

variable {m n L k : ℕ} {c : Schedule} {ρ δ : ℝ} {S P Z : Program} {U A : Cost}
  {B C : Basis m n} {t : Fin m → ℚ} {g : CVPBase.LLLState m n}
  {T : ℕ → ℕ} {us : List (Coeff n)} {r : Request m n} {q : Trial n}

/-- A converse to the list fold's pointwise estimate, including rank zero. -/
theorem listBits_le {xs : List (Coeff n)} (h : ∀ x ∈ xs, Twice.Fits k x) :
    listBits xs ≤ k := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    apply max_le
    · exact Finset.sup_le fun i _ => h x List.mem_cons_self i
    · exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

def dataWidth : Cost := fun _ L => L + InputBounds.W L + ResultBits.base L

theorem dataWidth_rate : HasRate dataWidth 0 :=
  (LinkRate.length_rate.add InputBounds.W_rate).add ResultBits.base_rate

/-- Match the actual tag and the two occurrence lists, leaving every
address up to the caller. -/
structure Matches (r : Request m n) (B : Basis m n) (t : Fin m → ℚ)
    (c : Schedule) (q : Trial n) : Prop where
  schedule : r.c = c
  basis : r.B = B
  target : r.t = t
  tag : r.w = q.tag
  left : r.xs = q.xs
  right : r.ys = q.ys

theorem warm_inputs (h : InputBounds.Bounds B t S U g L) (ok : Regime.Valid c n)
    (path : us ∈ (ForestInput.moving g.basis RecPlan.fair (NetCall.service S U) c 4).support)
    {u v : ℚ} (hotPos : v ∈ GridSolve.positions g.basis (hot c n))
    (basis : r.B = g.basis) (target : r.t = t)
    (xs : r.xs ∈ (Warm.make g.basis u v us RecPlan.fair c
      (ActualTags.queries g.basis t r.w).1).support)
    (ys : r.ys ∈ (Warm.make g.basis u v us RecPlan.fair c
      (ActualTags.queries g.basis t r.w).2).support) :
    Inputs r (dataWidth n L) (warmSize c n L) := by
  have left := listBits_le (warm_coefficients h ok path hotPos (h.targets.warm r.w).1 xs)
  have right := listBits_le (warm_coefficients h ok path hotPos (h.targets.warm r.w).2 ys)
  refine ⟨?_,?_,?_,warm_length xs L,warm_length ys L⟩
  · have := h.original.rows
    unfold dataWidth
    omega
  · rw [basis,target]
    have := h.targets.direct.length
    unfold dataWidth
    omega
  · unfold dataWidth Request.inputBits
    omega

theorem Matches.inputs (d : Matches r g.basis t c q) (h : InputBounds.Bounds B t S U g L)
    (ok : Regime.Valid c n)
    (path : us ∈ (ForestInput.moving g.basis RecPlan.fair (NetCall.service S U) c 4).support)
    (v : q.Valid g.basis t c us Z T) :
    Inputs r (dataWidth n L) (warmSize c n L) :=
  warm_inputs (u:=q.scales.1) h ok path v.hotPos d.basis d.target
    (by rw [d.left,d.tag]; exact v.first) (by rw [d.right,d.tag]; exact v.second)

/-- Recover support for the whole answer, combining the two optional
replies in their original order only in the dense case. -/
theorem Matches.support (d : Matches r C t c q) (v : q.Valid C t c us Z T) :
    q.answer ∈ (Orient.law r.c r.B r.t r.w r.xs r.ys Z T).support := by
  rw [d.schedule,d.basis,d.target,d.tag,d.left,d.right]
  rcases le_or_gt (q.size c) (2^n) with small|large
  · rw [Orient.law_sparse small,PMF.mem_support_pure_iff]
    exact v.sparse small
  · obtain ⟨first,second,eq⟩ := v.dense large
    rw [Orient.law_dense large]
    refine (PMF.mem_support_map_iff ..).mpr ⟨(q.forward,q.reverse),?_,eq.symm⟩
    exact (PMF.mem_support_bind_iff ..).mpr
      ⟨q.forward,first,(PMF.mem_support_map_iff ..).mpr ⟨q.reverse,second,rfl⟩⟩

/-- One supported trial in any original history, priced before the
actual host, storage and draws are chosen. -/
theorem warm (fit : Fits c ρ δ) (ha : HasRate A 0) (calls : Signed.Calls Z T)
    {K : ℕ} (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ)) :
    HasRate (fee c Z K dataWidth A) (1-gamma c) ∧
    HasRate (fun n L => (G c dataWidth n L).size) 0 ∧
    ∀ m n (B : Basis m n) (t : Fin m → ℚ) (S : Program) (U : Cost)
      (g : CVPBase.LLLState m n) us rs,
      let L := (cvpBits B t).length
      LinearIndependent ℚ B.col → Regime.main c n = true →
      g ∈ (Greedy.law B (Driver.rounds n) S U).support →
      History g.basis t c S Z U T us rs → ∀ q ∈ rs, ∀ (r : Request m n) (P : Program) (s : State),
      Matches r g.basis t c q → P.length.size ≤ A n L → r.F.size ≤ A n L → Entry r P Z s →
      ∃ μ, Execution r P Z T K s (fee c Z K dataWidth A n L) (G c dataWidth n L) μ ∧
        ∃ e ∈ μ.support, OrientFork.read n e.state.mem = q.answer := by
  refine ⟨fee_rate fit Z K dataWidth_rate ha,G_size_rate fit dataWidth_rate,?_⟩
  intro m n B t S U g us rs L ind main hg hist q hq r P s d host ptr entry
  have v := hist.valid q hq
  have h := d.inputs (InputBounds.of_support ind t hg) (Regime.runs_iff.mp main) hist.movement v
  obtain ⟨μ,paid⟩ := execute fit calls rate d.schedule h host ptr entry
  exact ⟨μ,paid,paid.realize (d.support v)⟩

#print axioms dataWidth
#print axioms listBits_le
#print axioms dataWidth_rate
#print axioms warm_inputs
#print axioms Matches.inputs
#print axioms Matches.support
#print axioms warm
end CVPRelease.OrientRate
