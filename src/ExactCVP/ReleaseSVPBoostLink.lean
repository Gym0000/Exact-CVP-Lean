import ExactCVP.ReleaseSVPBoostCustomer
import ExactCVP.ReleaseSVPBoostHistory

/-!
# Physical and adaptive continuations

At a query node the host segment can supply the exact conditional law.
Observations are mathematical marks of supported physical returns. The
host continues at its own final state with its actual remaining fuel.
-/

namespace CVPRelease.SVPBoost

open Guest CVPRelease.Flow
open Spec (Basis Coeff Shortest svpBits)
open LinftySVP.Algorithm (Program State)
open CVP.Parameters (Cost)
open scoped ENNReal

variable {α : Type} {H S : Program} {m n F p out d T k u : ℕ} {s : State} {Q : Basis m n}
  {τ : Cost}

/-- An unbundled placement theorem. Full rank discharges the decoder's
rank-versus-input-length requirement. The two reserved intervals may abut. -/
theorem placed (hQ : LinearIndependent ℚ Q.col) (pos : 0 < n) (sol : Trial S Q T)
    (pl : Placed H s.pc (code S k s.pc)) (vector : VectorCall.Start F p out s (svpBits Q))
    (lo : 258 ≤ p) (rank : s.mem 12 = ↑n) (dst : s.mem 13 = ↑d)
    (sep : out + 1 + (svpBits Q).length^2 ≤ d) (room : d + (svpBits Q).length^2 ≤ F) :
    ∃ μ, Run H S F p out d Q T k s μ := by
  have len := ShortBits.rank_cost Q hQ
  rw [← ShortBits.cap_eq] at sep room
  exact call pl ⟨vector, lo, pos, by omega, rank, dst, sep, room⟩ sol

/-- Add a mathematical output mark without changing memory, clocks or PC. -/
noncomputable def selectedExit (Q : Basis m n) (pos : 0 < n) (tie : Tie n) (d : ℕ)
    (w : Exit (Shots n)) : Exit (Coeff n) :=
  ⟨chooseWords Q pos (fun _ => tie) d (views w), w.state, w.ticks⟩

namespace Run

variable {μ : PMF (Exit (Shots n))} (r : Run H S F p out d Q T k s μ)
include r

theorem asSegment (pos : 0 < n) (tie : Tie n) :
    Segment H s (2 + k * (Decode.ticks (svpBits Q).length T + 1))
      (μ.map (selectedExit Q pos tie d)) ∧
    (μ.map (selectedExit Q pos tie d)).map Exit.value = output S Q T k pos tie := by
  constructor
  · let f : Shots n → Coeff n := fun es => chooseWords Q pos (fun _ => tie) d
      (es.map fun e => (e.state.mem : ℕ → ℤ))
    have eq : selectedExit Q pos tie d =
        (fun w : Exit (Shots n) => Exit.mk (f w.value) w.state w.ticks) := rfl
    rw [eq]
    exact r.physical.map f
  · rw [PMF.map_comp]
    exact r.selected_law pos tie

/-- Resume in the original host. The customer may use the full physical
exit, provided its value marginal is the specified function of the winner. -/
theorem resume (pos : 0 < n) (tie : Tie n) {B : ℕ}
    (next : Exit (Coeff n) → PMF (Exit α)) (K : Coeff n → PMF α)
    (phys : ∀ e ∈ (μ.map (selectedExit Q pos tie d)).support, Segment H e.state B (next e))
    (law : ∀ e ∈ (μ.map (selectedExit Q pos tie d)).support, (next e).map Exit.value = K e.value) :
    let η := Flow.sequence (μ.map (selectedExit Q pos tie d)) next
    Segment H s (2 + k * (Decode.ticks (svpBits Q).length T + 1) + B) η ∧
      η.map Exit.value = (output S Q T k pos tie).bind K := by
  obtain ⟨seg, marginal⟩ := r.asSegment pos tie
  refine ⟨seg.seq phys, ?_⟩
  rw [Flow.marginal, ← marginal]
  conv => rhs; rw [PMF.bind_map]
  exact Flow.bind_on law

/-- The same lower bound retains the return contract, an actual decoded
hit, exact optimality and all word-size bounds together. -/
theorem joint_success (pos : 0 < n) (hQ : LinearIndependent ℚ Q.col) (sol : Trial S Q T)
    (rule : Tape n → Tie n) :
    1 - error k ≤ μ.toOuterMeasure {w |
      let z := chooseWords Q pos rule d (views w)
      Returned H S F p out d Q T k s w ∧ Hit Q (replies w) ∧ Safe Q pos z ∧ Shortest Q z} := by
  have h := hit_probability pos hQ sol k
  rw [← r.law, PMF.toOuterMeasure_map_apply] at h
  refine h.trans (μ.toOuterMeasure_mono ?_)
  rintro w ⟨hit, hw⟩
  refine ⟨r.valid w hw, hit, (r.selected_words pos hQ rule hw).1, ?_⟩
  obtain ⟨z, hz, best⟩ := hit
  simp only [chooseWords, r.read_eq hw]
  exact select_hit _ _ _ hz best

end Run

/-- Substitute an actual batch in the first bind of an adaptive plan.
The next node sees both the complete observation and the selected tuple.
This equation includes the probability of every log and every leaf value. -/
theorem physical_ask (q : Query) (rank : Ranked q.matrix)
    (next : Tape q.rank → Coeff q.rank → Plan α u)
    {μ : PMF (Exit (Shots q.rank))}
    (r : Run H S F p out d q.matrix (q.budget τ) k s μ) :
    μ.bind (fun w =>
      let xs := (views w).map (readWords q.rank d)
      let z := chooseWords q.matrix q.pos q.rule d (views w)
      ((next xs z).run S τ k).map (prepend ⟨q, xs⟩)) =
    (Plan.ask q rank next).run S τ k := by
  rw [Plan.run_ask]
  exact r.bind q.pos q.rule (fun xs z => ((next xs z).run S τ k).map (prepend ⟨q, xs⟩))

/-- The conditional customer after any number of earlier replies. Fixing
the prefix changes the incumbent and leaves a fresh tail with the same law. -/
theorem bind_after {ν : PMF (Exit Simulation.Mark)}
    (r : Decode.Run H S F p out d n s (svpBits Q) T ν)
    (pos : 0 < n) (tie : Tie n) (prefixTape : Tape n) (k : ℕ)
    (K : Tape n → Coeff n → PMF α) :
    ν.bind (fun y =>
      let a := consume Q tie (select Q pos tie prefixTape) d y.state.mem
      (tapes S Q T k).bind fun xs =>
        K (prefixTape ++ readWords n d y.state.mem :: xs) (scan Q tie a xs)) =
    (tapes S Q T (k+1)).bind (fun ys =>
      K (prefixTape ++ ys) (select Q pos tie (prefixTape ++ ys))) := by
  rw [tapes_succ, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, select_append]
  exact r.bind_kernel (fun a => (tapes S Q T k).bind fun xs =>
    K (prefixTape ++ a :: xs) (scan Q tie (select Q pos tie prefixTape) (a :: xs)))

#print axioms placed
#print axioms Run.asSegment
#print axioms Run.resume
#print axioms Run.joint_success
#print axioms physical_ask
#print axioms bind_after

end CVPRelease.SVPBoost
