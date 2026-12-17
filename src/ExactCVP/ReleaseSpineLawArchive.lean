import ExactCVP.ReleaseSpineLawFold

/-!
# An instrumented recursive builder

The live component has exactly the type of the result of `RecPlan.grow`.
Only the other component records older tables. The recursive computation
uses local projections throughout and never consults the backward reader.
-/

namespace CVPRelease.SpineLaw

open CVPBase (gsLengthSq)
open RationalChart (projectOff)
open Spine (Frame plan)
open Projector (Problem)

variable {p n l k : ℕ} {A : Spec.Basis p n}
  {M : Type → Type} [Monad M] (bits : RecPlan.SupplyBits M)

/-- Save a snapshot without another sample. -/
def store {l : ℕ} (x : Rows l × History) : History := erase x.1 :: x.2

/-- Typed version of the recursive experiment retaining all the
intermediate outputs. Fuel zero has the same fallback as `grow`. -/
def archive (n b : ℕ) : (fuel : ℕ) → {l : ℕ} → (B : Spec.Basis p l) →
    (Fin p → ℚ) → (v : ℚ) → M (Rows (l - (Projector.step B v n).cut.val) × History)
  | 0, _, _, _, _ => pure ([], [])
  | k+1, _, B, y, v =>
    let z := Projector.step B v n
    match z.variance with
    | none => pure ([fun _ => 0], [])
    | some u =>
      let C := Projector.image B z.cut.val
      let x := projectOff B z.cut.val y
      archive n b k C x u >>= fun old =>
        (fun rows => (rows, store old)) <$>
          RecPlan.emit bits C x u (Pick.qSq v n z.index) n b old.1

/-- An erased view of all the typed recursive calls, starting at any suffix. -/
def snapshots (n b fuel : ℕ) (D : Problem p) (v : ℚ) : M History :=
  store <$> archive bits n b fuel D.basis D.target v

variable [LawfulMonad M]

private theorem mapped_bind {α β γ : Type} (μ : M α) (f : α → β) (g : β → M γ) :
    ((f <$> μ) >>= g) = (μ >>= fun a => g (f a)) := by
  rw [← bind_pure_comp, bind_assoc]
  simp only [pure_bind]

private theorem mapped_twice {α β γ : Type} (μ : M α) (f : α → β) (g : β → γ) :
    g <$> (f <$> μ) = (fun a => g (f a)) <$> μ := by
  rw [← bind_pure_comp g, mapped_bind, bind_pure_comp]

/-- Erasing the log is a semantics-preserving transformation for every
lawful supply of bits, even when the fuel bound is inadequate. -/
theorem archive_fst (n b fuel : ℕ) (B : Spec.Basis p l) (y : Fin p → ℚ) (v : ℚ) :
    Prod.fst <$> archive bits n b fuel B y v = RecPlan.grow bits n b fuel B y v := by
  induction fuel generalizing l B y v with
  | zero => rw [archive, RecPlan.grow, map_pure]
  | succ k ih =>
    rw [archive, RecPlan.grow]
    cases move : (Projector.step B v n).variance with
    | none => simp only [map_pure]
    | some u =>
      dsimp only
      rw [map_bind, ← ih, mapped_bind]
      apply bind_congr
      intro old
      rw [mapped_twice]
      exact id_map _

theorem snapshots_top (n b fuel : ℕ) (B : Spec.Basis p l) (y : Fin p → ℚ) (v : ℚ) :
    top <$> snapshots bits n b fuel ⟨l, B, y⟩ v =
      erase <$> RecPlan.grow bits n b fuel B y v := by
  rw [snapshots, ← archive_fst bits, mapped_twice, mapped_twice]
  rfl

theorem snapshots_stop (D : Problem p) (v : ℚ)
    (stop : (Projector.step D.basis v n).variance = none) (b k : ℕ) :
    snapshots bits n b (k+1) D v = pure [terminal] := by
  have rank : D.cols - (Projector.step D.basis v n).cut.val = 0 :=
    Nat.sub_eq_zero_of_le ((Projector.step_none_iff _ _ _).mp stop).ge
  rw [snapshots, archive, stop]
  dsimp only
  rw [map_pure, store, erase_terminal rank]

theorem snapshots_step (D : Problem p) (v u : ℚ)
    (move : (Projector.step D.basis v n).variance = some u) (b k : ℕ) :
    let z := Projector.step D.basis v n
    let child := D.cut z.cut.val
    snapshots bits n b (k+1) D v =
      (snapshots bits n b k child u >>=
        extend (invoke bits n b u (Pick.qSq v n z.index) child)) := by
  intro z child
  rw [snapshots, archive, move]
  dsimp only
  rw [map_bind, snapshots, mapped_bind]
  apply bind_congr
  intro old
  rw [mapped_twice, extend, invoke, mapped_twice]
  have get : top (store old) = erase old.1 := rfl
  dsimp only [child, Problem.cut, z]
  rw [get, read_erase]
  rfl

omit [LawfulMonad M] in
/-- An erased recursive law can be moved across an equality of column
counts without transporting any PMF or monadic state. -/
theorem snapshots_cast (e : k = l) (B : Spec.Basis p l) (y : Fin p → ℚ)
    (v : ℚ) (n b fuel : ℕ) :
    snapshots bits n b fuel ⟨k, B.submatrix id (Fin.cast e), y⟩ v =
      snapshots bits n b fuel ⟨l, B, y⟩ v := by
  subst k
  rfl

/-- Match a complete chronological suffix to the independent typed
recursion. Each step spends one unit of fuel, including a zero cut. -/
theorem trace_joint {fs : List (Frame n)} (tr : Spine.Trace (gsLengthSq A) n fs)
    (t : Fin p → ℚ) (b : ℕ) :
    ∀ {f : Frame n}, fs.head? = some f → ∀ fuel, fs.length ≤ fuel →
      joint bits A t b fs.reverse = snapshots bits n b fuel (atFrame A t f) f.variance := by
  induction tr with
  | @last g ctx stop =>
    intro f hd fuel len
    obtain rfl : g = f := Option.some.inj hd
    cases fuel with
    | zero => simp at len
    | succ k =>
      have he : Projector.step (atFrame A t g).basis g.variance n = g.result := step_eq ctx
      rw [snapshots_stop bits _ _ (by rw [he, stop])]
      rfl
  | @more a g gs ctx edge rest ih =>
    intro f hd fuel len
    obtain rfl : a = f := Option.some.inj hd
    cases fuel with
    | zero => simp at len
    | succ k =>
      have he : Projector.step (atFrame A t a).basis a.variance n = a.result := step_eq ctx
      have move := congrArg Next.Result.variance he |>.trans edge.variance
      have cg := rest.context g List.mem_cons_self
      rw [joint_step, ih rfl k (Nat.le_of_succ_le_succ len), kernel_eq bits cg,
        snapshots_step bits _ _ _ move]
      rw [next_step ctx edge, he]
      rfl

/-- Joint agreement for the complete plan. No rank, reduction, confidence
or target restriction is needed beyond positivity of the seed. -/
theorem plan_joint (A : Spec.Basis p n) (t : Fin p → ℚ) {v : ℚ} (pos : 0 < v) (b : ℕ) :
    joint bits A t b (plan (gsLengthSq A) v n).reverse =
      store <$> archive bits n b (n+1) A t v := by
  have tr := Spine.plan_trace le_rfl (CVPBase.gsLengthSq_nonneg A) pos
  rw [trace_joint bits tr t b (Spine.head_plan ..) (n+1) (Spine.length_plan ..).2, first]
  rfl

theorem plan_top (A : Spec.Basis p n) (t : Fin p → ℚ) {v : ℚ} (pos : 0 < v) (b : ℕ) :
    top <$> joint bits A t b (plan (gsLengthSq A) v n).reverse =
      erase <$> RecPlan.build bits n b A t v := by
  rw [plan_joint bits A t pos]
  exact snapshots_top bits n b (n+1) A t v

#print axioms store
#print axioms archive
#print axioms snapshots
#print axioms mapped_bind
#print axioms mapped_twice
#print axioms snapshots_cast
#print axioms archive_fst
#print axioms snapshots_top
#print axioms snapshots_stop
#print axioms snapshots_step
#print axioms trace_joint
#print axioms plan_joint
#print axioms plan_top

end CVPRelease.SpineLaw
