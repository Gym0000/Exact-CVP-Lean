import ExactCVP.ReleaseReverseLaw

/-!
# The state and the scalar certificate at each position

The zero-filled state before a draw can be reconstructed from the output.
Reachability refers to the implemented scalar kernels, so the bound on
centers need only hold for suffixes the finite reader can actually produce.
-/

namespace CVPRelease.Reverse

open GDD.Sampling
open Scalar (Tape)
open ScalarBounds (tapeBound ratBits signedBits CandidateBounds)

variable {d b w p : ℕ} {q : Fin d → ℚ} {c : Fin d → State d → ℚ}

/-- Keep the strictly later coordinates, zeroing the current and earlier ones. -/
def before (i : Fin d) (z : State d) : State d := fun j => if i < j then z j else 0

theorem before_congr {i : Fin d} {z v : State d} (h : ∀ j, i < j → z j = v j) :
    before i z = before i v := by
  funext j
  unfold before
  split
  · exact h _ ‹_›
  · rfl

theorem before_last (z : State (d + 1)) : before (Fin.last d) z = fun _ => 0 := by
  funext j
  exact ite_eq_right (not_lt_of_ge (Fin.le_last j))

theorem before_snoc (i : Fin d) (z : State d) (a : ℤ) :
    before i.castSucc (Fin.snoc z a) = Fin.snoc (before i z) a := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [before]
  · simp [before]

/-- The reader at a position sees exactly the final strict suffix and no
other draws. Its chunk is indexed by the original coordinate. -/
theorem loop_apply (f : Fin d → State d → Tape b → ℤ) (x : Fin d → Tape b)
    (i : Fin d) :
    loop d f x i = f i (before i (loop d f x)) (x i) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [before_last, loop, Fin.snoc_last]
    · simp only [loop, Fin.snoc_castSucc, before_snoc]
      exact ih _ _ _

theorem program_apply (w p : ℕ) (q : Fin d → ℚ) (c : Fin d → State d → ℚ)
    (x : Tape (tapeBits d w p)) (i : Fin d) :
    program w p q c x i = draw p (q i) (c i (before i (program w p q c x)))
      (Scalar.chunk (w := tapeBound w p) x i) :=
  loop_apply (fun j z => draw p (q j) (c j z))
    (Scalar.chunk (n := d) (w := tapeBound w p) x) i

/-- Exact flat addresses of the bits presented to the original scalar program.
The number of addresses depends on this path's center. -/
theorem program_read (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) (x : Tape (tapeBits d w p)) (i : Fin d) :
    let z := program w p q c x
    let a := c i (before i z)
    z i = Scalar.program (.shifted a) (q i) (delta p)
      (fun j => x (address i (j.castLE (needed_le (hq i) (hw i) hp a)))) :=
  (program_apply w p q c x i).trans (draw_eq (hq i) (hw i) hp _ _)

/-- A state is reachable if it is the state before the given position on
some positive-mass path of the rounded reverse sampler. -/
def Reachable (p : ℕ) (q : Fin d → ℚ) (c : Fin d → State d → ℚ) (i : Fin d) (v : State d) : Prop :=
  ∃ z ∈ (reversePMF 0 d (kernel p q c)).support, before i z = v

theorem support_iff (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) (z : State d) :
    z ∈ (reversePMF 0 d (kernel p q c)).support ↔
      ∃ x : Tape (tapeBits d w p), program w p q c x = z := by
  rw [← program_law hq hw hp, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_, hx⟩
    rw [PMF.mem_support_iff, Draw.uniform_apply]
    simp

/-- Equivalently, the state occurs on some deterministic flat tape. -/
theorem reachable_iff (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) (i : Fin d) (v : State d) :
    Reachable p q c i v ↔
      ∃ x : Tape (tapeBits d w p), before i (program w p q c x) = v := by
  constructor
  · rintro ⟨z, hz, hv⟩
    obtain ⟨x, rfl⟩ := (support_iff hq hw hp c z).mp hz
    exact ⟨x, hv⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, (support_iff hq hw hp c _).mpr ⟨x, rfl⟩, rfl⟩

/-- Number of attempted index/coin pairs for one chunk, including rejected indices. -/
def trials (p : ℕ) (q a : ℚ) (x : Tape b) : ℕ :=
  (Scalar.run (.shifted a) q (delta p) (takeBits (needed p q a) x)).1

/-- Per-coordinate certificate that requires no bound on the center. -/
structure Path (w p : ℕ) (q a : ℚ) (x : Tape (tapeBound w p)) (k : ℤ) : Prop where
  prefix_fits : needed p q a ≤ tapeBound w p
  value : k = draw p q a x
  positive : 0 < trials p q a x
  cap : trials p q a x ≤ ScalarBounds.attempts p
  slots : trials p q a x * (ScalarBounds.indexBits q a p + ScalarBounds.coinBits p) ≤ needed p q a
  window : k ∈ scalarWindow (.shifted a) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p))

theorem draw_path {q : ℚ} (hq : 0 < q) (hw : ratBits q ≤ w) (hp : 1 ≤ p)
    (a : ℚ) (x : Tape (tapeBound w p)) : Path w p q a x (draw p q a x) := by
  have hs := Scalar.program_path (.shifted a) q (delta p) (takeBits (needed p q a) x)
  refine ⟨needed_le hq hw hp a, rfl, hs.1, ?_, ?_, ?_⟩
  · rw [← ScalarBounds.scalarBudgetJ_dyadic, ← delta_eq]
    exact hs.2.1
  · rw [ScalarBounds.indexBits_eq hq, ← ScalarBounds.scalarBudgetCoinBits_eq, ← delta_eq]
    exact Scalar.attempted_bits_le (.shifted a) q (delta p) (takeBits (needed p q a) x)
  · rw [← delta_eq]
    exact hs.2.2

/-- Every tape satisfies the window, attempt and bit bounds at the actual
adaptively chosen centers, even when one or more scalar calls time out. -/
theorem program_path (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (c : Fin d → State d → ℚ) (x : Tape (tapeBits d w p)) (i : Fin d) :
    let z := program w p q c x
    Path w p (q i) (c i (before i z)) (Scalar.chunk x i) (z i) := by
  dsimp only
  exact (program_apply w p q c x i).symm ▸
    draw_path (hq i) (hw i) hp (c i (before i (program w p q c x))) (Scalar.chunk x i)

/-- Endpoint, mode and operand bounds for every legal proposal at the center
actually reached. The center width can differ from the tape allocation width. -/
theorem resources_at {u : ℕ} (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (hc : ∀ i v, Reachable p q c i v → ratBits (c i v) ≤ u)
    (x : Tape (tapeBits d w p)) (i : Fin d) :
    let z := program w p q c x
    ScalarBounds.ShiftedBounds (q i) (c i (before i z)) (max w u) p := by
  have hr := (reachable_iff hq hw hp c i _).mpr ⟨x, rfl⟩
  exact ScalarBounds.shifted_bounds (hq i) ((hw i).trans (le_max_left w u))
    ((hc i _ hr).trans (le_max_right w u)) hp

/-- In particular the returned coordinate has the full candidate certificate,
including the signed length bound `max w u + p + 5`. -/
theorem program_bounds {u : ℕ} (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (hc : ∀ i v, Reachable p q c i v → ratBits (c i v) ≤ u)
    (x : Tape (tapeBits d w p)) (i : Fin d) :
    let z := program w p q c x
    CandidateBounds (q i) (c i (before i z)) (max w u) p (z i) := by
  exact (resources_at hq hw hp hc x i).candidate _ (program_path hq hw hp c x i).window

theorem signedBits_le (hq : ∀ i, 0 < q i) (hw : ∀ i, ratBits (q i) ≤ w)
    (hp : 1 ≤ p) (hc : ∀ i v, Reachable p q c i v → ratBits (c i v) ≤ w)
    (x : Tape (tapeBits d w p)) (i : Fin d) :
    signedBits (program w p q c x i) ≤ w + p + 5 := by
  simpa only [max_self] using (program_bounds hq hw hp hc x i).signed

end CVPRelease.Reverse
