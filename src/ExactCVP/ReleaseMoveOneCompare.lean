import ExactCVP.ReleaseMoveOneCases

/-! # Coupling the physical return to the syntactic weak draw

The parser accepts some noncanonical spellings and has a finite length
cap. The syntactic decoder tests storage of the canonical encoding. Use
the same guest state to interpret both, including on all error paths.
-/

namespace CVPRelease.MoveOne

open LinftySVP.Algorithm (Program State)
open Spec (Basis Coeff)
open MatVec (Mat)
open NetTape (Plan Call)
open CVPRelease.Flow (Exit)
open CVP.Parameters (Cost)
open scoped ENNReal

variable {P b o m n h u : ℕ} {e : ℤ} {X : Mat m n} {A : Basis m n}
  {H S : Program} {s v : State} {plan : Plan m n}
  {ν : PMF (Exit (Coeff n))} {τ : Cost}

/-- A sufficient condition only for replacing the *physical* service by
the syntactic one with exact equality, on every prepared call. -/
def Agree (S : Program) (τ : Cost) (A : Basis m n) (h : ℕ) : Prop :=
  ∀ x : NetTape.Tape n h, ∀ c, NetTape.prepare A h x = .ask c →
    ∀ t ∈ (Rect.states S τ c.query).support,
      NetCall.unpack (Decode.reply n (ShortBits.cap (IssuedClip.length c)) t.mem) =
        Rect.readCoeff n t.mem

def matchEvent (A : Basis m n) (u : ℕ) : Set (Exit (Coeff n) × Coeff n) :=
  {p | p.1.value = Moves.clip A u p.2}

/-- The second marginal is the unclipped syntactic answer from the same call. -/
theorem Dispatch.compare (d : Dispatch H S v P b o u h e X A τ plan ν) :
    ∃ θ : PMF (Exit (Coeff n) × Coeff n), θ.map Prod.fst = ν ∧
      θ.map Prod.snd = NetTape.answer (Rect.replies S τ) plan ∧
      (2:ℝ≥0∞)/3 ≤ θ.toOuterMeasure (matchEvent A u) := by
  have branch := d.branch
  cases plan with
  | padding | rejected =>
    refine ⟨ν.map (fun j => (j,0)),?_,?_,?_⟩
    · rw [PMF.map_comp]
      exact PMF.map_id ν
    · rw [PMF.map_comp,NetTape.answer_no_query _ rfl]
      exact PMF.map_const ..
    · rw [PMF.toOuterMeasure_map_apply, (PMF.toOuterMeasure_apply_eq_one_iff ..).mpr ?_]
      · rw [ENNReal.div_le_iff (by norm_num) (by norm_num),one_mul]; norm_num
      intro j hj
      change j.value = Moves.clip A u 0
      rw [IssuedClip.clip_zero]
      exact (Local.result branch hj).2.2.1
  | ask c =>
    obtain ⟨a,μ,ξ,_,_,ans,f,rfl⟩ := (show Called .. from branch)
    obtain ⟨finish,eq,visit⟩ := f.coupled
    let pair := fun y => ((finish y).after 1,c.decode (Rect.readCoeff n y.value.guest.mem))
    refine ⟨μ.map pair,?_,?_,?_⟩
    · rw [eq,PMF.map_comp,PMF.map_comp]
      rfl
    · rw [PMF.map_comp,NetTape.answer_states,Rect.states,← ans.execution.exactLaw,PMF.map_comp]
      rfl
    · rw [PMF.toOuterMeasure_map_apply]
      refine ans.success.trans (μ.toOuterMeasure_mono ?_)
      rintro y ⟨⟨z,stored,best,_⟩,hy⟩
      have good := Decode.reply_answer ans.pos stored (ShortBits.shortest_answer_length _ ans.full best)
      have read := (f.issued.read_eq hy).trans ((f.issued.observed hy).1.trans good)
      change (finish y).value = Moves.clip A u (c.decode (Rect.readCoeff n y.value.guest.mem))
      rw [(visit y hy).answer,read,Rect.readCoeff_of_stores stored]
      rfl

private theorem bind_bound {α β : Type} {p : PMF α} {f : α → PMF β} {E : Set β} {a : ℝ≥0∞}
    (le : ∀ x ∈ p.support, a ≤ (f x).toOuterMeasure E) :
    a ≤ (p.bind f).toOuterMeasure E := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc
    a = ∑' x, p x * a := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
    _ ≤ _ := by
      apply tsum_le_tsum
      intro x
      by_cases hx : x ∈ p.support
      · exact mul_le_mul_right (le x hx) _
      · simp [show p x = 0 from not_ne_iff.mp hx]

/-- The full physical exit, with counters and final state intact, is coupled
to Weak.draw. Local paths agree surely and every legal ask agrees with
probability at least two thirds. No conditioning on success is used. -/
theorem Run.compare (g : Run H S s P b o u h e X A τ ν) :
    ∃ θ : PMF (Exit (Coeff n) × Coeff n), θ.map Prod.fst = ν ∧
      θ.map Prod.snd = Weak.draw A S τ h ∧
      (2:ℝ≥0∞)/3 ≤ θ.toOuterMeasure (matchEvent A u) := by
  classical
  obtain ⟨μ,κ,chain,rfl⟩ := g.coupled
  have each (y : Exit (NetTape.Tape n h)) :
      ∃ θ : PMF (Exit (Coeff n) × Coeff n), y ∈ μ.support →
        θ.map Prod.fst = κ y ∧
        θ.map Prod.snd = NetTape.answer (Rect.replies S τ) (NetTape.prepare A h y.value) ∧
        (2:ℝ≥0∞)/3 ≤ θ.toOuterMeasure (matchEvent A u) := by
    by_cases hy : y ∈ μ.support
    · obtain ⟨_,_,d⟩ := chain.next y hy
      obtain ⟨θ,hθ⟩ := d.compare
      exact ⟨θ,fun _ => hθ⟩
    · exact ⟨PMF.pure (⟨0,y.state,0⟩,0),fun hy' => (hy hy').elim⟩
  choose θ ok using each
  let pay (y : Exit (NetTape.Tape n h)) (a : Exit (Coeff n) × Coeff n) :=
    ((a.1.after 19).after y.ticks,a.2)
  refine ⟨μ.bind (fun y => (θ y).map (pay y)),?_,?_,?_⟩
  · rw [PMF.map_bind,joined,Flow.sequence]
    apply Flow.bind_on
    intro y hy
    rw [← (ok y hy).1,PMF.map_comp,PMF.map_comp,PMF.map_comp]
    rfl
  · rw [PMF.map_bind,← NetTape.fairBits_bind_eq,← chain.draw.fair,PMF.bind_map]
    apply Flow.bind_on
    intro y hy
    rw [PMF.map_comp]
    exact (ok y hy).2.1
  · apply bind_bound
    intro y hy
    rw [PMF.toOuterMeasure_map_apply]
    exact (ok y hy).2.2

/-- Equality with the clipped syntactic weak draw when the two output
readers agree on the actual guest support of the prepared queries. -/
theorem Run.weak_eq (g : Run H S s P b o u h e X A τ ν) (same : Agree S τ A h) :
    ν.map (fun j => Edge.rowView j.state.mem o n) = (Weak.draw A S τ h).map (Moves.clip A u) := by
  rw [g.bufferLaw,← NetTape.draw_eq_weak]
  apply congrArg (PMF.map (Moves.clip A u))
  rw [NetTape.draw,NetTape.draw,PMF.bind_map,PMF.bind_map]
  apply Flow.bind_on
  intro x _
  simp only [Function.comp_apply]
  cases eq : NetTape.prepare A h x with
  | padding | rejected => rfl
  | ask c =>
    have kernel : NetCall.service S τ c.query = Rect.replies S τ c.query := by
      rw [NetCall.service,Decode.kernel,PMF.map_comp,Rect.replies,Rect.states]
      exact IssuedClip.Flow.map_on (fun t ht => same x c eq t ht)
    change (NetCall.service S τ c.query).map c.decode = (Rect.replies S τ c.query).map c.decode
    rw [kernel]

#print axioms Run.compare
#print axioms Run.weak_eq

end CVPRelease.MoveOne
