import ExactCVP.ReleaseSpineLawEmit

/-!
# A left fold over a backward reader

Each adjacent pair is oriented as (earlier, later). After reading the
terminal record the accumulator is the singleton table. One more read
permits exactly one emission at the later record. The first chronological
record has no predecessor and there is no emission at that record.
-/

namespace CVPRelease.SpineLaw

open Spine (Frame Follows Context)
open RecPlan (fair)

variable {p n : ℕ}
  {xs : Fin n → ℚ} {fs : List (Frame n)}
  {M : Type → Type} [Monad M] {S : Type}

abbrev Step (M : Type → Type) (n : ℕ) (S : Type) := Frame n → Frame n → S → M S

/-- Each new read pairs the earlier record with the one in hand. -/
def pairWith : List (Frame n) → Frame n → List (Frame n × Frame n)
  | [], _ => []
  | f :: rest, g => (f,g) :: pairWith rest f

/-- Consecutive records in the order the emissions run. -/
def edges : List (Frame n) → List (Frame n × Frame n)
  | g :: rest => pairWith rest g
  | [] => []

theorem edges_cons (g f : Frame n) (rest : List (Frame n)) :
    edges (g :: f :: rest) = (f,g) :: edges (f :: rest) := rfl

theorem edges_length (back : List (Frame n)) : (edges back).length = back.length - 1 := by
  induction back with
  | nil => rfl
  | cons g rest ih =>
    cases rest with
    | nil => rfl
    | cons f rest => rw [edges_cons, List.length_cons, ih]; simp

theorem edges_snoc (rest : List (Frame n)) (g f : Frame n) :
    edges (rest ++ [g,f]) = edges (rest ++ [g]) ++ [(f,g)] := by
  induction rest with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y rest =>
      simp only [List.cons_append, edges_cons]
      exact congrArg ((y,x) :: ·) ih

/-- Process a backward list with any state and any source of effects. -/
def sweep (next : Step M n S) (init : M S) (back : List (Frame n)) : M S :=
  (edges back).foldl (fun law pair => law >>= next pair.1 pair.2) init

theorem sweep_single (next : Step M n S) (init : M S) (f : Frame n) :
    sweep next init [f] = init := rfl

theorem sweep_step (next : Step M n S) (init : M S) (f g : Frame n) (fs : List (Frame n)) :
    sweep next init (f :: g :: fs).reverse =
      (sweep next init (g :: fs).reverse >>= next f g) := by
  simp only [sweep, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
    edges_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A step can be justified on the actual child computation alone.
The invariant can mention every field of the already processed suffix. -/
theorem sweep_induction (tr : Spine.Trace xs n fs) (next : Step M n S) (init : M S)
    (P : List (Frame n) → M S → Prop)
    (last : ∀ f, Context xs n f → f.result.variance = none → P [f] init)
    (step : ∀ f g gs, Context xs n f → Follows f g → Spine.Trace xs n (g :: gs) →
      ∀ μ, P (g :: gs) μ → P (f :: g :: gs) (μ >>= next f g)) :
    P fs (sweep next init fs.reverse) := by
  induction tr with
  | last ctx stop => exact last _ ctx stop
  | more ctx edge tail ih =>
    rw [sweep_step]
    exact step _ _ _ ctx edge tail _ ih

/-- The whole table made available to the next read. -/
def top (h : History) : Table := h.headD []

/-- Keep the old child and all its descendants on the same outcome. -/
def extend (K : Table → M Table) (h : History) : M History :=
  (fun ys => ys :: h) <$> K (top h)

def joint (bits : RecPlan.SupplyBits M) (A : Spec.Basis p n) (t : Fin p → ℚ)
    (b : ℕ) (back : List (Frame n)) : M History :=
  sweep (fun f g => extend (kernel bits A t b f g)) (pure [terminal]) back

/-- The same traversal with a single live table. -/
def finalTable (bits : RecPlan.SupplyBits M) (A : Spec.Basis p n) (t : Fin p → ℚ)
    (b : ℕ) (back : List (Frame n)) : M Table :=
  sweep (kernel bits A t b) (pure terminal) back

theorem joint_single (bits : RecPlan.SupplyBits M) (A : Spec.Basis p n) (t : Fin p → ℚ)
    (b : ℕ) (f : Frame n) : joint bits A t b [f] = pure [terminal] := rfl

theorem joint_step (bits : RecPlan.SupplyBits M) (A : Spec.Basis p n) (t : Fin p → ℚ)
    (b : ℕ) (f g : Frame n) (fs : List (Frame n)) :
    joint bits A t b (f :: g :: fs).reverse =
      (joint bits A t b (g :: fs).reverse >>= extend (kernel bits A t b f g)) :=
  sweep_step _ _ _ _ _

theorem joint_bind (A : Spec.Basis p n) (t : Fin p → ℚ)
    (b : ℕ) (f g : Frame n) (fs : List (Frame n)) :
    joint fair A t b (f :: g :: fs).reverse =
      (joint fair A t b (g :: fs).reverse).bind (fun h =>
        (kernel fair A t b f g (top h)).map (fun ys => ys :: h)) :=
  joint_step fair A t b f g fs

theorem final_bind (A : Spec.Basis p n) (t : Fin p → ℚ)
    (b : ℕ) (f g : Frame n) (fs : List (Frame n)) :
    finalTable fair A t b (f :: g :: fs).reverse =
      (finalTable fair A t b (g :: fs).reverse).bind (kernel fair A t b f g) :=
  sweep_step _ _ _ _ _

/-- Projecting a history onto its live table commutes with the fold,
even on a list of descriptors supplied independently of a spine. -/
theorem top_joint (A : Spec.Basis p n) (t : Fin p → ℚ) (b : ℕ) (back : List (Frame n)) :
    (joint fair A t b back).map top = finalTable fair A t b back := by
  unfold joint finalTable sweep
  generalize edges back = es
  have go (μ : PMF History) :
      (es.foldl (fun law e => law.bind (extend (kernel fair A t b e.1 e.2))) μ).map top =
        es.foldl (fun law e => law.bind (kernel fair A t b e.1 e.2)) (μ.map top) := by
    induction es generalizing μ with
    | nil => rfl
    | cons e es ih =>
      rw [List.foldl_cons, List.foldl_cons, ih]
      apply congrArg (List.foldl _ · es)
      rw [PMF.map_bind, PMF.bind_map]
      apply congrArg (PMF.bind μ)
      funext h
      change ((kernel fair A t b e.1 e.2 (top h)).map (fun ys => ys :: h)).map top = _
      rw [PMF.map_comp]
      exact PMF.map_id _
  have h := go (PMF.pure [terminal])
  rw [PMF.pure_map] at h
  exact h

/-- Removing the newest table recovers the whole child law, including
any dependencies between its tables. -/
theorem tail_joint (A : Spec.Basis p n) (t : Fin p → ℚ) (b : ℕ)
    (f g : Frame n) (fs : List (Frame n)) :
    (joint fair A t b (f :: g :: fs).reverse).map List.tail =
      joint fair A t b (g :: fs).reverse := by
  rw [joint_bind, PMF.map_bind]
  refine Eq.trans ?_ (PMF.bind_pure _)
  apply congrArg (PMF.bind _)
  funext h
  rw [PMF.map_comp]
  exact PMF.map_const _ _

/-- An exact conditional probability identity, valid also when the
proposed child history has zero probability. -/
theorem joint_atom (A : Spec.Basis p n) (t : Fin p → ℚ) (b : ℕ) (f g : Frame n)
    (fs : List (Frame n)) (y : Table) (h : History) :
    joint fair A t b (f :: g :: fs).reverse (y :: h) =
      joint fair A t b (g :: fs).reverse h * kernel fair A t b f g (top h) y := by
  classical
  rw [joint_bind, PMF.bind_apply, tsum_eq_single h]
  · rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro x hx
      simp [Ne.symm hx]
  · intro h' ne
    simp [PMF.map_apply, Ne.symm ne]

#print axioms Step
#print axioms pairWith
#print axioms edges
#print axioms sweep
#print axioms top
#print axioms extend
#print axioms joint
#print axioms finalTable
#print axioms edges_cons
#print axioms edges_length
#print axioms edges_snoc
#print axioms sweep_single
#print axioms sweep_step
#print axioms joint_single
#print axioms joint_step
#print axioms sweep_induction
#print axioms joint_bind
#print axioms final_bind
#print axioms top_joint
#print axioms tail_joint
#print axioms joint_atom

end CVPRelease.SpineLaw
