import ExactCVP.ReleaseRecursiveWidthForest

/-!
# Exact finite paths of the recursive constructor

A path records the actual strings in request order, from the deepest
forest back to the first one. Each string has the size determined by the
preceding result. Neither the terminal singleton nor fuel exhaustion makes
a request. The correspondence with PMF support holds on arbitrary inputs.
-/

namespace CVPRelease.RecursiveWidth

open CVP.IntegerAveraging RationalChart RecPlan

/-- A string together with the length of the request that produced it. -/
abbrev Tape := (L : ℕ) × Front.Bits L

/-- Total number of requested bits, counting repeated strings separately. -/
def bitCount (ts : List Tape) : ℕ := ts.foldl (fun acc x => acc + x.1) 0

theorem bitCount_append (ts : List Tape) (x : Tape) :
    bitCount (ts ++ [x]) = bitCount ts + x.1 := by
  rw [bitCount, List.foldl_append]
  rfl

/-- The graph of the actual tape-dependent recursion. In the recursive
case the continuation is exactly the one identified by `emit_eq`. -/
inductive Path (n b : ℕ) {p : ℕ} : (fuel : ℕ) → {m : ℕ} → (A : Spec.Basis p m) →
    (t : Fin p → ℚ) → (v : ℚ) → List (Vec (m-(Projector.step A v n).cut.val)) →
    List Tape → Prop where
  | exhausted {m : ℕ} (A : Spec.Basis p m) (t : Fin p → ℚ) (v : ℚ) :
      Path n b 0 A t v [] []
  | terminal {m f : ℕ} {A : Spec.Basis p m} {t : Fin p → ℚ} {v : ℚ}
      (stop : (Projector.step A v n).variance = none) :
      Path n b (f+1) A t v [fun _ => 0] []
  | more {m f : ℕ} {A : Spec.Basis p m} {t : Fin p → ℚ} {v u : ℚ}
      (move : (Projector.step A v n).variance = some u)
      {ts : List Tape} {child}
      (tail : Path n b f (Projector.image A (Projector.step A v n).cut.val)
        (projectOff A (Projector.step A v n).cut.val t) u child ts)
      (x : Front.Bits (request n b (Projector.image A (Projector.step A v n).cut.val)
        (projectOff A (Projector.step A v n).cut.val t) u child)) :
      Path n b (f+1) A t v
        (onTape n b (Projector.image A (Projector.step A v n).cut.val)
          (projectOff A (Projector.step A v n).cut.val t) u
          (Pick.qSq v n (Projector.step A v n).index) child x)
        (ts ++ [⟨_, x⟩])

variable {p m n b f : ℕ} {A : Spec.Basis p m} {t : Fin p → ℚ} {v : ℚ}
    {ys : List (Vec (m-(Projector.step A v n).cut.val))} {ts : List Tape}

/-- All strings, even those returning empty lists, are supported. -/
theorem Path.support (path : Path n b f A t v ys ts) :
    ys ∈ (grow fair n b f A t v).support := by
  induction path with
  | exhausted =>
    rw [grow]
    exact (PMF.mem_support_pure_iff ..).mpr rfl
  | terminal stop =>
    rw [grow, stop]
    exact (PMF.mem_support_pure_iff ..).mpr rfl
  | more move tail x ih =>
    rw [grow, move]
    exact (PMF.mem_support_bind_iff ..).mpr
      ⟨_, ih, (emit_support ..).mpr ⟨x, rfl⟩⟩

/-- Decompose support using the child first, then the tape conditional
on exactly that child. No equality of reservations across paths is needed. -/
theorem path_of_support (h : ys ∈ (grow fair n b f A t v).support) :
    ∃ ts, Path n b f A t v ys ts := by
  induction f generalizing m A t v with
  | zero =>
    rw [grow] at h
    obtain rfl := (PMF.mem_support_pure_iff ..).mp h
    exact ⟨[], .exhausted A t v⟩
  | succ f ih =>
    rw [grow] at h
    cases move : (Projector.step A v n).variance with
    | none =>
      rw [move] at h
      obtain rfl := (PMF.mem_support_pure_iff ..).mp h
      exact ⟨[], .terminal move⟩
    | some u =>
      rw [move] at h
      obtain ⟨child, hc, he⟩ := (PMF.mem_support_bind_iff ..).mp h
      obtain ⟨ts, tail⟩ := ih hc
      obtain ⟨x, rfl⟩ := (emit_support ..).mp he
      exact ⟨_, .more move tail x⟩

theorem grow_support_iff :
    ys ∈ (grow fair n b f A t v).support ↔ ∃ ts, Path n b f A t v ys ts :=
  ⟨path_of_support, fun ⟨_, path⟩ => path.support⟩

theorem build_support_iff :
    ys ∈ (build fair n b A t v).support ↔ ∃ ts, Path n b (m+1) A t v ys ts :=
  grow_support_iff

end CVPRelease.RecursiveWidth
