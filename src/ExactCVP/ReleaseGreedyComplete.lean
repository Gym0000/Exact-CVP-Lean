import ExactCVP.ReleaseGreedyHalt

/-! # A public-input theorem for the unconditional implementation of preprocessing -/
namespace CVPRelease.GreedyMachine
open LinftySVP.Algorithm (Program State execute EveryExecution loadBits)
open CVP.Parameters (Schedule HasRate)
open Spec (Basis cvpBits)
open Greedy (replay)
open GDD.Prob (eventProb)

variable {c : Schedule} {S : Program} {m n : ℕ} {ρ : ℝ}

private theorem charged {x : List Bool} {H : Program} {a b : ℕ} {z : State}
    (h : b = 3*(x.length+1)^2 + 2*(a+1)) (hz : z ∈ (execute H x (b+1)).support)
    (ht : z.time ≤ a+1) : z.time ≤ b ∧ z.peak ≤ b := by
  have peak := LinftySVP.Algorithm.peak_le_input_plus_twice_time H (b+1) (loadBits x) z hz
  have size := LinftySVP.Algorithm.space_loadBits_le x
  constructor <;> omega

private theorem enough_steps {a b L : ℕ} (h : b = 3*(L+1)^2 + 2*(a+1)) :
    a+1 ≤ b+1 := by omega

private theorem transfer {α β : Type} {p : PMF α} {q : PMF β} {f : α → β}
    (h : p.map f = q) (E : Set β) : eventProb q E = eventProb p {v | f v ∈ E} := by
  rw [← h,eventProb,eventProb,PMF.toOuterMeasure_map_apply]; rfl

/-- Only native memory is observed. The time and peak bound is shared
by all paths, including arbitrary solver failures. -/
def AcceptedAt (c : Schedule) (S : Program) (U : CVP.Parameters.Cost)
    (A : Basis m n) (t : Fin m → ℚ) (b : ℕ) : Prop :=
    let ν := execute (program c S) (cvpBits A t) (b+1)
    EveryExecution (program c S) (cvpBits A t) (b+1) b b
      (fun v => Greedy.Output A (read m n v)) ∧
    (ν.map (fun z => read m n z.mem)) = Greedy.law A (Driver.rounds n) S U ∧
    26/27 ≤ eventProb ν {z | read m n z.mem ∈ Driver.Good A} ∧
    ∀ z ∈ ν.support, z.pc = GreedyGate.next S ∧
      ∃ x ∈ (Greedy.history A (Driver.rounds n) S U n).support,
        read m n z.mem = replay A x n ∧
        ∃ a, FlagImage.resident c A t x n a z ∧
          a.free ≤ FlagImage.reached (Update.plan c S).grow n (cvpBits A t).length n

/-- Observation at a supplied fuel. Keeping the horizon symbolic avoids
evaluating a large resource polynomial during kernel conversion. -/
theorem at_bound (A : Basis m n) (t : Fin m → ℚ)
    (full : LinearIndependent ℚ A.col) (hc : 100000 ≤ c.q) (hs : Spec.ExactSVP S ρ)
    (b : ℕ) (paid : b = 3*((cvpBits A t).length+1)^2 +
      2*(fee c S (Rect.cost hs) n (cvpBits A t).length+1)) :
    AcceptedAt c S (Rect.cost hs) A t b := by
  unfold AcceptedAt
  intro ν
  have enough := enough_steps paid
  have result := exact full t (fun _ => hc) hs enough
  refine ⟨?_,result.1,?_,?_⟩
  · intro z hz
    have hz' := result.2 z hz
    have terms := charged (H:=program c S) (x:=cvpBits A t) paid hz hz'.2.2.1
    refine ⟨hz'.1,terms.1,terms.2,?_⟩
    obtain ⟨x,_,out,_⟩ := hz'.2.2.2
    rw [out]
    exact Greedy.replay_output A x full
  · exact (Driver.prepared A hs full).trans_eq (transfer result.1 (Driver.Good A))
  · intro z hz
    have out := result.2 z hz
    exact ⟨out.2.1,out.2.2.2⟩

#print axioms at_bound

theorem formula (c : Schedule) (S : Program) (U : CVP.Parameters.Cost) (n L : ℕ) :
    allowance c S U n L = 3*(L+1)^2 + 2*(fee c S U n L+1) := rfl

/-- A complete, closed program with a solver-relative bound and no
assumptions on any host subroutine. -/
theorem release (hc : 100000 ≤ c.q) (hs : Spec.ExactSVP S ρ) :
    (program c S).length = 1604 + 16*S.length ∧
    HasRate (allowance c S (Rect.cost hs)) (max 0 ρ) ∧
    ∀ m n, ∀ A : Basis m n, ∀ t : Fin m → ℚ, LinearIndependent ℚ A.col →
      AcceptedAt c S (Rect.cost hs) A t (allowance c S (Rect.cost hs) n (cvpBits A t).length) :=
  ⟨length c S,allowance_rate c S (le_max_left ..)
    ((Rect.cost_rate hs).raise (le_max_right ..)),
    fun _ n A t full => at_bound A t full hc hs _ (formula c S (Rect.cost hs) n (cvpBits A t).length)⟩

theorem faster (hc : 100000 ≤ c.q) (hs : Spec.ExactSVP S ρ) (hr : ρ < 1) :
    max 0 ρ < 1 ∧ HasRate (allowance c S (Rect.cost hs)) (max 0 ρ) :=
  ⟨max_lt zero_lt_one hr, (release hc hs).2.1⟩

#print axioms release
#print axioms faster
end CVPRelease.GreedyMachine
