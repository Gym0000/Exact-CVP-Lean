import ExactCVP.ReleaseStreamQuality

/-!
# Main-rank public machine through the complete shared net

Only exact SVP is used. The postcondition describes a live input to the
unimplemented grid traversal, observed here by an extra halt. Its success
probability refers to the value of the finite remaining walk.
-/
namespace CVPRelease.StreamPrefix
open LinftySVP.Algorithm (State Program EveryExecution execute loadBits)
open CVP.Parameters (Cost HasRate Schedule Fits alpha withSpace)
open Spec (Basis cvpBits)
open StreamGate (first read MemoryAt)
open GDD.Prob (eventProb eventProb_map)

noncomputable def clock (c : Schedule) (S : Program) (U : Cost) : Cost :=
  withSpace (fun n L => work stop c S U n L + 1)

variable {c : Schedule} {S : Program} {ρ δ : ℝ} {m n : ℕ}

theorem rate (fit : Fits c ρ δ) (hs : Spec.ExactSVP S ρ) :
    HasRate (clock c S (Rect.cost hs)) (1-alpha c) := by
  have pos := sub_nonneg.mpr fit.alpha_lt_one.le
  exact ((paid fit (Rect.cost_rate hs) S stop).add ((LinkRate.const_rate 1).raise pos)).space pos

def AtHalt (c : Schedule) (S : Program) (U : Cost)
    (A : Basis m n) (t : Fin m → ℚ) (B : ℕ) : Prop :=
  let μ := execute (program c S) (cvpBits A t) (B+1)
  EveryExecution (program c S) (cvpBits A t) (B+1) B B
    (fun v => ∃ y ∈ (law c S U A).support,
      read m n v = observe A y ∧ ∃ a, MemoryAt c A t y.1 y.2 a v) ∧
  (∀ z ∈ μ.support, z.pc = first S) ∧
  (μ.map fun z => read m n z.mem) = (law c S U A).map (observe A) ∧
  91/96 ≤ eventProb μ {z | read m n z.mem ∈ Useful A t c}

theorem halt (fit : Fits c ρ δ) (hs : Spec.ExactSVP S ρ) (main : Regime.main c n = true)
    (A : Basis m n) (t : Fin m → ℚ) (full : LinearIndependent ℚ A.col)
    (B : ℕ) (eq : B = clock c S (Rect.cost hs) n (cvpBits A t).length) :
    AtHalt c S (Rect.cost hs) A t B := by
  unfold AtHalt
  intro μ
  let a := work stop c S (Rect.cost hs) n (cvpBits A t).length + 1
  change B = 3*((cvpBits A t).length+1)^2 + (a+a) at eq
  have fuel : a ≤ B+1 := by omega
  obtain ⟨mapping,paths⟩ := observed full t fit.qmin main hs fuel
  refine ⟨?_,fun z hz => (paths z hz).2.1,mapping,?_⟩
  · intro z hz
    have space := LinftySVP.Algorithm.peak_le_input_plus_twice_time (program c S) (B+1)
      (loadBits (cvpBits A t)) z hz
    have initial := LinftySVP.Algorithm.space_loadBits_le (cvpBits A t)
    obtain ⟨done,_,dt,stored⟩ := paths z hz
    change z.time ≤ a at dt
    exact ⟨done,by omega,by omega,stored⟩
  · have lower := joint A t hs fit (Regime.runs_iff.mp main) full
    rw [← mapping,eventProb_map] at lower
    exact lower

theorem release (fit : Fits c ρ δ) (hs : Spec.ExactSVP S ρ) :
    (program c S).length = 3929 + 32*S.length ∧
    HasRate (clock c S (Rect.cost hs)) (1-alpha c) ∧
    ∀ m n, Regime.main c n = true → ∀ A : Basis m n, ∀ t : Fin m → ℚ,
      LinearIndependent ℚ A.col →
        AtHalt c S (Rect.cost hs) A t (clock c S (Rect.cost hs) n (cvpBits A t).length) :=
  ⟨length c S,rate fit hs,fun _ _ main A t full => halt fit hs main A t full _ rfl⟩

#print axioms program
#print axioms rate
#print axioms halt
#print axioms release
end CVPRelease.StreamPrefix
