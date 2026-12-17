import ExactCVP.ReleaseMoves
import ExactCVP.ReleaseResidue
import ExactCVP.ReleaseDrawLaw
import ExactCVP.ReleaseRect
import ExactCVP.ReleaseNetTapeMass

/-!
# A movement draw from one fresh finite tape

* `length_eq` gives the exact bit count and `unpack_bijective` accounts for every bit.
* `prepare`, `Plan.query?` and `Plan.finish` implement the deterministic host.
* `tape_law` keeps the padding atom for any external service.
* `prepare_legal` and `prepare_rank` certify all issued queries.
* `padding_prob`, `modulus_prob`, `residue_prob` and `multiplier_prob` give exact masses.
* `program_bind_eq` and `draw_eq_weak` identify the complete law for the standalone program.
* `service_point_rank` and `rank_bound` transfer the point guarantees to this tape.
-/

namespace CVPRelease.NetTape

open CVP.Parameters CVP.FixedMoves GDD.Prob
open LinftySVP.Algorithm (Program)

variable {m n : ℕ} (A : Spec.Basis m n) (S : Program) (T : Cost)

/-- Exact equality with the original weak sampler at every height. The
host supplies only the finite uniform tape. The single reply kernel keeps
the entire output law of the external program, including failures. -/
theorem draw_eq_weak (H : ℕ) :
    draw A (Rect.replies S T) H = Weak.draw A S T H :=
  draw_law A (Rect.replies S T) H

/-- Explicit pushforward and bind on the flat function type. -/
theorem uniform_bind_eq (H : ℕ) :
    ((Draw.uniform (Fin (length n H) → Bool)).map (prepare A H)).bind
      (answer (Rect.replies S T)) = Weak.draw A S T H :=
  draw_eq_weak A S T H

/-- Direct interpretation of the executable host with the actual reply kernel. -/
theorem program_bind_eq (H : ℕ) :
    ((Draw.uniform (Fin (length n H) → Bool)).bind fun bits =>
      program A H bits PMF.pure PMF.map (Rect.replies S T)) = Weak.draw A S T H := by
  rw [← uniform_bind_eq, PMF.bind_map]
  rfl

/-- The ordered finite fair-bit law gives the same result. -/
theorem fairBits_bind_eq (H : ℕ) :
    ((Draw.fairBits (length n H)).bind fun x =>
      answer (Rect.replies S T) (prepare A H x)) = Weak.draw A S T H := by
  rw [Draw.fairBits_uniform]
  exact program_bind_eq A S T H

/-- A zero coefficient reply and a missing reply agree with the same deterministic fallback. -/
theorem finish_failure (plan : Plan m n) :
    plan.finish none = 0 ∧ plan.finish (some 0) = 0 := by
  cases plan with
  | padding | rejected => exact ⟨rfl, rfl⟩
  | ask c => exact ⟨rfl, decode_zero c⟩

/-- Neither padding nor a rejected pivot consults the service. -/
theorem answer_no_query (K : Service m n) {plan : Plan m n} (h : plan.query? = none) :
    answer K plan = PMF.pure 0 := by
  rw [answer, Plan.run, h]
  exact congrArg PMF.pure (finish_failure plan).1

/-- Empty rank costs no call, even for a service with arbitrary error behavior. -/
theorem draw_zero_rank (B : Spec.Basis m 0) (K : Service m 0) (H : ℕ) :
    draw B K H = PMF.pure 0 := by
  rw [draw, PMF.bind_map]
  have he : answer K ∘ prepare B H = fun _ => PMF.pure 0 :=
    funext fun x => answer_no_query K (rank_zero B H x)
  rw [he, PMF.bind_const]

/-- The actual standalone failure bit also gives zero after decoding and scaling. -/
theorem stored_failure (plan : Plan m n) {mem : LinftySVP.Algorithm.Memory}
    (h : Spec.Stores mem [false]) : plan.finish (some (Rect.readCoeff n mem)) = 0 := by
  rw [Rect.readCoeff_failure h]
  exact (finish_failure plan).2

/-- On an issued call the external service samples its own state, including
all faulty executions and tied minima. Only the query is passed to the service. -/
theorem answer_states (c : Call m n) :
    answer (Rect.replies S T) (.ask c) =
      (Rect.states S T c.query).map (fun s => c.decode (Rect.readCoeff n s.mem)) := by
  change ((Rect.replies S T c.query).map c.decode) = _
  rw [Rect.replies, PMF.map_comp]
  rfl

variable (hA : LinearIndependent ℚ A.col)

include hA in
/-- A point guarantee for an arbitrary reply kernel. Only its mass on the
shortest replies to legal matrices is required. The count condition occurs
in the proof of the guarantee and is never tested by the program. -/
theorem service_point_rank (K : Service m n)
    (hK : ∀ Q : Spec.Basis m n, 0 < n → LinearIndependent ℚ Q.col →
      (2 : ℝ) / 3 ≤ eventProb (K Q) {c | Spec.Shortest Q c})
    {x : Ambient m} (hx : x ∈ lattice A) (hne : x ≠ 0)
    (H : ℕ) (hH : Mixture.coeffCount (point A) x ≤ 2 ^ H) :
    1 / ((Weak.tax H : ℝ) * Mixture.coeffCount (point A) x) ≤
      eventProb (draw A K H) {c | point A c = x} := by
  let R := Rect.serviceKernel A (Mixture.exactDraws n) K
  have forces : Mixture.Forces R (Isometry.basis A hA) := by
    apply Rect.service_forces A hA K
    intro q inst z D Q h
    obtain ⟨hn, _, _, hQ, _⟩ := Rect.prepare_legal A hA h
    exact hK Q hn hQ
  let E := {c | point A c = x}
  have pre : Mixture.orZero ⁻¹' E = some '' E := by
    ext o
    cases o with
    | none =>
      change (point A 0 = x) ↔ none ∈ some '' E
      simp [Rect.point_zero, Ne.symm hne]
    | some c => simp [Mixture.orZero]
  have rank := (Rect.sameNorm A hA).image_rank R forces hx hne H hH
  have retain := Residue.paddedLaw_ge R H 1 (some '' E)
  rw [pow_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at retain
  rw [draw_law, eventProb_map, pre]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left rank (by norm_num : (0 : ℝ) ≤ 1/2)).trans retain)
  unfold Weak.tax
  push_cast
  rw [← mul_div_mul_comm, one_mul]
  apply le_of_eq
  congr 1
  ring

variable {S} {ρ : ℝ} (hS : Spec.ExactSVP S ρ)

include hA in
/-- The exact program specification supplies the service premise at every height. -/
theorem point_rank {x : Ambient m} (hx : x ∈ lattice A) (hne : x ≠ 0)
    (H : ℕ) (hH : Mixture.coeffCount (point A) x ≤ 2 ^ H) :
    1 / ((Weak.tax H : ℝ) * Mixture.coeffCount (point A) x) ≤
      eventProb (draw A (Rect.replies S (Rect.cost hS)) H) {c | point A c = x} :=
  service_point_rank A hA _ (fun Q => Rect.query_success Q hS) hx hne H hH

include hA in
/-- Time and sparse peak for the external solver alone, uniformly over
every host tape and every supported state on its optional call. -/
theorem issued_resources {H : ℕ} {bits : Tape n H} {c : Call m n}
    (h : prepare A H bits = .ask c) (s : LinftySVP.Algorithm.State)
    (hs : s ∈ (Rect.states S (Rect.cost hS) c.query).support) :
    s.halted = true ∧
      s.time ≤ Rect.queryCap (Rect.cost hS) n ((Spec.svpBits A).length + H) ∧
      s.peak ≤ Rect.queryCap (Rect.cost hS) n ((Spec.svpBits A).length + H) := by
  obtain ⟨q, hq, hw, z, hz, _⟩ := prepare_witness A h
  let : NeZero q := ⟨hq.ne'⟩
  exact Rect.issued_resources A hS hA hw hz s hs

include hA in
/-- The public ball height suffices for every nonzero point in that ball. -/
theorem rank_bound (u : ℕ) (x : Ambient m) (hx : x ∈ lattice A) (hne : x ≠ 0)
    (hu : ‖x‖ ≤ (2 : ℝ) ^ u) :
    let H := Weak.height A u
    1 / ((Weak.tax H : ℝ) * Mixture.coeffCount (point A) x) ≤
      ((draw A (Rect.replies S (Rect.cost hS)) H).map (point A) x).toReal := by
  intro H
  rw [draw_eq_weak]
  exact Weak.rank_bound A hA hS u x hx hne hu

end CVPRelease.NetTape
