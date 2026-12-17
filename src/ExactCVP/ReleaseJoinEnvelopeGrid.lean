import ExactCVP.ReleaseJoinEnvelopeWarm

/-!
# Counting both dense orientations over the actual hot scan

Drop the direct calls and the single fallback from the chronological
action list. Each surviving action makes at most two dense calls.
The factor four inside the boost is included even at the smallest ranks.
-/

namespace CVPRelease.JoinEnvelope

open CVP.Parameters (Schedule Cost HasRate Fits gamma beta alpha labels cold hot
  expTwo_le expTwo_nat)
open LinftySVP.Algorithm (Program)
open Spec (Basis Coeff)
open InputBounds (W)
open LinkRate (const_rate scale_rate mul_zero_rate)

variable {m n L : ℕ} {c : Schedule} {ρ δ : ℝ} {S Z : Program} {U F : Cost}
  {A B : Basis m n} {t : Fin m → ℚ} {g : CVPBase.LLLState m n}
  {T : ℕ → ℕ} {us : List (Coeff n)}

/-- The original hot actions with repetitions, in execution order. -/
noncomputable def hotTurns (A : Basis m n) (t : Fin m → ℚ) (c : Schedule)
    (us : List (Coeff n)) (Z : Program) (T : ℕ → ℕ) :=
  (GridOrder.turns A t c us (GridSolve.search A t c Z T)).drop
    ((GridSolve.positions A (cold c n)).length + 1)

def repetitions (A : Basis m n) (c : Schedule) :=
  (GridSolve.positions A (cold c n)).length *
    ((GridSolve.positions A (hot c n)).length * (GridSolve.blockSize c n * 4))

theorem hotTurns_length (A : Basis m n) (t : Fin m → ℚ) (c : Schedule)
    (us : List (Coeff n)) (Z : Program) (T : ℕ → ℕ) :
    (hotTurns A t c us Z T).length = repetitions A c := by
  rw [hotTurns,List.length_drop,GridOrder.shape,repetitions]
  omega

theorem hotTurns_eq (A : Basis m n) (t : Fin m → ℚ) (c : Schedule)
    (us : List (Coeff n)) (Z : Program) (T : ℕ → ℕ) :
    hotTurns A t c us Z T =
      (GridSolve.positions A (cold c n)).flatMap
        (FirstFold.blockActs (GridOrder.trialLaw A t c us (GridSolve.search A t c Z T))
          (GridSolve.positions A (hot c n)) (GridSolve.blockSize c n * 4)) := by
  have drop {α : Type} (xs : List α) (a : α) (ys : List α) :
      (xs ++ a :: ys).drop (xs.length + 1) = ys := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact ih
  rw [hotTurns, GridOrder.turns, FirstFold.pairPruned]
  simpa only [List.length_map] using drop
    ((GridSolve.positions A (cold c n)).map (GridOrder.directLaw A t c us)) (PMF.pure 0)
    ((GridSolve.positions A (cold c n)).flatMap
      (FirstFold.blockActs (GridOrder.trialLaw A t c us (GridSolve.search A t c Z T))
        (GridSolve.positions A (hot c n)) (GridSolve.blockSize c n * 4)))

/-- This suffix belongs to the law of the original walk with any fixed
solver and any clock, including a nonmonotone clock. -/
theorem walk_eq (A : Basis m n) (t : Fin m → ℚ) (c : Schedule)
    (us : List (Coeff n)) (Z : Program) (T : ℕ → ℕ) :
    GridSolve.walk A t RecPlan.fair c us (GridSolve.search A t c Z T) =
      (FirstFold.seqP (((GridSolve.positions A (cold c n)).map (GridOrder.directLaw A t c us)) ++
        (PMF.pure 0 :: hotTurns A t c us Z T))).map (CleanList.choose A t) := by
  rw [GridOrder.order,hotTurns_eq]
  rfl

/-- Recover the actual lists for an arbitrary supported trial. No tag,
list or service answer needs to be favorable. -/
theorem trial_inputs
    (path : us ∈ (ForestInput.moving A RecPlan.fair (NetCall.service S U) c 4).support)
    {μ : PMF (Coeff n)} (turn : μ ∈ hotTurns A t c us Z T)
    {z : Coeff n} (hz : z ∈ μ.support) :
    ∃ w xs ys, z ∈ (Orient.law c A t w xs ys Z T).support ∧
      (xs.length * ys.length * 2 ^ hot c n ≤ 2 ^ n ∨
        (0 < xs.length ∧ 0 < ys.length ∧
        ∀ D : GroupGate.Data m n, D.c = c → D.shift = ActualTags.bitLift w →
          Order A t D xs ys → WarmInput A t c S U D)) := by
  rw [hotTurns_eq] at turn
  obtain ⟨u,hu,sub⟩ := List.mem_flatMap.mp turn
  obtain ⟨v,hv,rep⟩ := List.mem_flatMap.mp sub
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp rep
  rw [GridOrder.trialLaw,Warm.trial] at hz
  obtain ⟨w,_,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
  rw [Warm.atTag] at hz
  obtain ⟨xs,hx,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
  obtain ⟨ys,hy,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
  refine ⟨w,xs,ys,hz,?_⟩
  rcases le_or_gt (xs.length * ys.length * 2 ^ hot c n) (2 ^ n) with small | large
  · exact .inl small
  have pos := (Nat.zero_le _).trans_lt large
  have pair := (Nat.pos_of_mul_pos_right pos)
  exact .inr ⟨Nat.pos_of_mul_pos_right pair,Nat.pos_of_mul_pos_left pair,
    fun _ eq shift order => ⟨eq,us,path,u,hu,v,hv,w,shift,xs,hx,ys,hy,order⟩⟩

/-- Two possible orientations per trial. Empty position lists cost no calls. -/
def calls (c : Schedule) : Cost := fun n L => 2 * (W L * (GridSolve.blockSize c n * 4))

theorem repetitions_le (h : InputBounds.Bounds B t S U g L) (c : Schedule) :
    2 * repetitions g.basis c ≤ calls c n L := by
  rw [repetitions, ← Nat.mul_assoc _ _ (GridSolve.blockSize c n * 4)]
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _
    (h.grid.pairs (cold c n) (hot c n)))

theorem hotTurns_le (h : InputBounds.Bounds B t S U g L) (c : Schedule)
    (us : List (Coeff n)) (Z : Program) (T : ℕ → ℕ) :
    2 * (hotTurns g.basis t c us Z T).length ≤ calls c n L := by
  rw [hotTurns_length]
  exact repetitions_le h c

theorem labels_rate (fit : Fits c ρ δ) :
    HasRate (fun n _ => 2 ^ labels c n) (beta c) := by
  refine ⟨0,fun η hη => ⟨1,one_pos,fun n _ => ?_⟩⟩
  rw [pow_zero,mul_one,Nat.cast_one,one_mul,Nat.cast_pow,Nat.cast_ofNat,← expTwo_nat]
  exact expTwo_le ((fit.floor_labels n).1.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hη.le) (Nat.cast_nonneg _)))

theorem calls_rate (fit : Fits c ρ δ) : HasRate (calls c) (beta c) := by
  have per := mul_zero_rate (scale_rate 32 (labels_rate fit)) (const_rate 4)
  have all := InputBounds.W_rate.mul per
  rw [zero_add] at all
  exact scale_rate 2 all

def gridFee (c : Schedule) (F : Cost) (len : ℕ) : Cost := fun n L =>
  calls c n L * warmFee c F len n L

def gridRoom (c : Schedule) : Cost := fun n L => calls c n L * warmRoom c n L

theorem gridFee_rate (fit : Fits c ρ δ) (hf : HasRate F 0) (len : ℕ) :
    HasRate (gridFee c F len) (1 - gamma c + beta c) := by
  rw [add_comm]
  exact (calls_rate fit).mul (warmFee_rate fit hf len)

theorem gridRoom_rate (fit : Fits c ρ δ) :
    HasRate (gridRoom c) (1 - gamma c + beta c) := by
  rw [add_comm]
  exact (calls_rate fit).mul (warmRoom_rate fit)

/-- The tighter cumulative exponent also fits the overall schedule. -/
theorem schedule_rate (fit : Fits c ρ δ) (hf : HasRate F 0) (len : ℕ) :
    HasRate (gridFee c F len) (1 - alpha c) ∧ HasRate (gridRoom c) (1 - alpha c) := by
  have le : 1 - gamma c + beta c ≤ 1 - alpha c := by linarith only [fit.margins.trials]
  exact ⟨(gridFee_rate fit hf len).raise le,(gridRoom_rate fit).raise le⟩

end CVPRelease.JoinEnvelope
