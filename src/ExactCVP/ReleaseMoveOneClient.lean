import ExactCVP.ReleaseMoveOneBoundary

/-! # Clients of the real clipped output law -/

namespace CVPRelease.MoveOne

open LinftySVP.Algorithm (Program State)
open Spec (Basis Coeff)
open MatVec (Mat)
open NetTape (Call Plan)
open CVPRelease.Flow (Exit)
open CVP.Parameters (Cost)
open CVP.FixedMoves GDD.Prob

variable {P b o m n h u : ℕ} {e : ℤ} {X : Mat m n} {A : Basis m n}
  {H S : Program} {s : State} {ν : PMF (Exit (Coeff n))} {τ : Cost}
  {ρ : ℝ} {c : Call m n} {x : NetTape.Tape n h} {t : State} {j : Exit (Coeff n)}

namespace Run

/-- At the public ball height the physical buffer retains the weak point
guarantee directly, including arbitrary behavior on guest errors. -/
theorem rank_bound (hs : Spec.ExactSVP S ρ)
    (g : Run H S s P b o u (Weak.height A u) e X A (Rect.cost hs) ν)
    (v : Ambient m) (hv : v ∈ lattice A) (nz : v ≠ 0) (bound : ‖v‖ ≤ (2:ℝ)^u) :
    1 / ((Weak.tax (Weak.height A u) : ℝ) * Mixture.coeffCount (point A) v) ≤
      eventProb (ν.map (fun j => Edge.rowView j.state.mem o n)) {z | point A z = v} := by
  rw [g.bufferLaw,eventProb_map]
  have lower := NetTape.service_point_rank A g.full (NetCall.service S (Rect.cost hs))
    (NetCall.honest hs) hv nz (Weak.height A u) (Rect.ball_count A g.full u hv nz bound)
  refine lower.trans (eventProb_mono _ ?_)
  intro z hz
  change point A z = v at hz
  change point A (Moves.clip A u z) = v
  rwa [Moves.clip_of_le A (by rwa [hz])]

variable (g : Run H S s P b o u h e X A τ ν)
include g

theorem badHeader (eq : NetTape.prepare A h x = .ask c) (ht : t ∈ (Rect.states S τ c.query).support)
    (bad : t.mem 0 ≤ 0 ∨ (ShortBits.cap (IssuedClip.length c) : ℤ) < t.mem 0) :
    ∃ j ∈ ν.support, sample P n h j.state = x ∧ request P h A j.state = .ask c ∧
      j.state.mem 2 = 0 ∧ j.state.mem 216 = 0 ∧ j.value = 0 ∧
      Edge.RowAt j.state.mem o (0 : Coeff n) := by
  apply g.malformed eq ht
  rintro ⟨fields,stored,fit,_⟩
  have yes := Decode.marked_iff.mpr ⟨_,stored,fit⟩
  rw [Decode.marked,decide_eq_true_eq] at yes
  omega

theorem failureBit (eq : NetTape.prepare A h x = .ask c) (ht : t ∈ (Rect.states S τ c.query).support)
    (fail : Spec.Stores t.mem [false]) :
    ∃ j ∈ ν.support, sample P n h j.state = x ∧ request P h A j.state = .ask c ∧
      j.state.mem 2 = 0 ∧ j.state.mem 216 = 0 ∧ j.value = 0 ∧
      Edge.RowAt j.state.mem o (0 : Coeff n) := by
  apply g.malformed eq ht
  rintro ⟨fields,stored,_,_⟩
  have wrong := fail.2.symm.trans stored.2
  simp at wrong

/-- A present zero is distinct from malformed input, despite the identical
n zero output cells. -/
theorem presentZero (eq : NetTape.prepare A h x = .ask c)
    (ht : t ∈ (Rect.states S τ c.query).support)
    (stored : Spec.Stores t.mem (Spec.answer (0 : Coeff n))) :
    ∃ j ∈ ν.support, sample P n h j.state = x ∧ j.state.mem 2 = 1 ∧
      Issued.read n j.state.mem = some 0 ∧ j.value = 0 ∧
      Edge.RowAt j.state.mem o (0 : Coeff n) := by
  obtain ⟨pos,full,_⟩ := NetTape.prepare_legal A g.full eq
  have fit : (Spec.answer (0 : Coeff n)).length ≤ ShortBits.cap (IssuedClip.length c) := by
    exact ShortBits.answer_length_le_cap (ShortBits.rank_cost _ full) (fun _ => Nat.zero_le _)
  obtain ⟨j,hj,bits,_,read,_⟩ := g.reaches_reply eq ht
  rw [Decode.reply_answer pos stored fit] at read
  have flag : j.state.mem 2 = 1 := by
    rw [Issued.read,Decode.observe] at read
    split at read
    · assumption
    · contradiction
  exact ⟨j,hj,bits,flag,read,g.zero hj (.inr read)⟩

/-- The cut is inclusive, measured on the decoded movement before clipping. -/
theorem threshold (hj : j ∈ ν.support)
    (atCut : ‖point A ((request P h A j.state).finish (Issued.read n j.state.mem))‖ = (2:ℝ)^u) :
    Edge.rowView j.state.mem o n = (request P h A j.state).finish (Issued.read n j.state.mem) :=
  (funext (g.result hj).row).trans ((g.clipped hj).2.1 atCut.le)

theorem outside (hj : j ∈ ν.support)
    (large : (2:ℝ)^u < ‖point A ((request P h A j.state).finish (Issued.read n j.state.mem))‖) :
    Edge.RowAt j.state.mem o (0 : Coeff n) :=
  (g.clipped hj).2.2 large ▸ (g.result hj).row

end Run
end CVPRelease.MoveOne
