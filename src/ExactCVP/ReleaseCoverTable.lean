import ExactCVP.ReleaseCoverTree

/-!
# A reference suffix table for every finite history

The table uses the observed squared minimum and equality of whole integer
coordinate vectors. Its analysis uses the minimum of the complete translate
only after the deterministic function has been defined.
-/

noncomputable section
namespace CVPRelease.Cover

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.ParityMass
open GDD.Prob

variable {m n N B : ℕ} {E : Type*} [NormedAddCommGroup E] {K : AddSubgroup E}
    (e : K ≃+ ((Fin (15 * 0) ⊕ Fin m) → ℤ)) (M : Maps (15 * 0) m)
    (b : K ≃+ Vec n) (order : Fin n ≃ Fin (15 * 0) ⊕ Fin m)
    (t : E) (q : ℝ) (n₀ w : ℕ)

/-- Squared score of the translated point. -/
def score (K : AddSubgroup E) (t : E) (v : K) : ℝ := ‖-t + (v : E)‖ ^ 2

/-- The deterministic reference result on raw records. Equality is tested
using all coordinates under `b`. Only the closed score cutoff uses `t` and `q`. -/
def table (history : List (Batch N n)) : Finset K :=
  letI : DecidableEq K := b.injective.decidableEq
  asFinset (postprocess (one e M b order w) (score K t) ((n₀ : ℝ) ^ 3 * q ^ 2) history)

/-- Exact specification in terms of the observed minimum on any history. -/
theorem mem_table (history : List (Batch N n)) (v : K) :
    v ∈ table e M b order t q n₀ w history ↔
      v ∈ collect (one e M b order w) history ∧
      ∃ a, observedMin (score K t) (collect (one e M b order w) history) = some a ∧
        score K t v ≤ a + (n₀ : ℝ) ^ 3 * q ^ 2 := by
  let _ : DecidableEq K := b.injective.decidableEq
  exact mem_select (score K t) _ _ v

/-- Equivalently compare against every observed point, including at equality.
This form does not need an inhabited input or an externally supplied minimum. -/
theorem mem_table_iff (history : List (Batch N n)) (v : K) :
    v ∈ table e M b order t q n₀ w history ↔
      v ∈ collect (one e M b order w) history ∧
      ∀ u ∈ collect (one e M b order w) history,
        score K t v ≤ score K t u + (n₀ : ℝ) ^ 3 * q ^ 2 := by
  rw [mem_table]
  let xs := collect (one e M b order w) history
  constructor
  · rintro ⟨hv, a, ha, hc⟩
    exact ⟨hv, fun u hu =>
      hc.trans (add_le_add_left ((observedMin_eq_some _ _).mp ha |>.2 u hu) _)⟩
  · rintro ⟨hv, hc⟩
    cases ha : observedMin (score K t) xs with
    | none =>
      rw [observedMin, List.min?_eq_none_iff, List.map_eq_nil_iff] at ha
      exact False.elim (List.not_mem_nil (ha ▸ (show v ∈ xs from hv)))
    | some a =>
      obtain ⟨u, hu, rfl⟩ := ((observedMin_eq_some _ _).mp ha).1
      exact ⟨hv, _, rfl, hc u hu⟩

/-- No member of an observed score tie is removed in favor of another.
In particular this holds for distinct points of the same parity. -/
theorem table_keeps_ties (history : List (Batch N n)) {u v : K}
    (hu : u ∈ table e M b order t q n₀ w history)
    (hv : v ∈ collect (one e M b order w) history) (he : score K t v = score K t u) :
    v ∈ table e M b order t q n₀ w history := by
  rw [mem_table] at hu ⊢
  rw [he]
  exact ⟨hv, hu.2⟩

theorem table_empty_of_no_output (history : List (Batch N n))
    (h : collect (one e M b order w) history = []) :
    table e M b order t q n₀ w history = ∅ := by
  ext v
  simp [mem_table, h]

@[simp] theorem table_nil :
    table e M b order t q n₀ w ([] : List (Batch N n)) = ∅ :=
  table_empty_of_no_output e M b order t q n₀ w _ rfl

/-- The finite result cannot exceed the combined caps, even if coverage fails. -/
theorem table_card_le (history : List (Batch N n)) :
    (table e M b order t q n₀ w history).card ≤ history.length * 2 ^ (n + 4 * w) := by
  let _ : DecidableEq K := b.injective.decidableEq
  refine le_trans ?_ (collect_length_le e M b order w history)
  refine (Finset.card_le_card ?_).trans (List.toFinset_card_le _)
  exact fun v hv => List.mem_toFinset.mpr (((mem_table ..).mp hv).1)

/-- Even on a failed run, any observed member of the desired closed window
survives. Extra points can occur when the true minimum was missed. -/
theorem keep_of_le (history : List (Batch N n)) {v : K}
    (hv : v ∈ collect (one e M b order w) history)
    (hle : score K t v ≤ offset K (-t) + (n₀ : ℝ) ^ 3 * q ^ 2) :
    v ∈ table e M b order t q n₀ w history := by
  rw [mem_table_iff]
  exact ⟨hv, fun u _ => hle.trans (add_le_add_left (offset_le K (-t) u) _)⟩

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology K]

/-- The complete table contains a global minimizer. Coverage therefore
identifies the observed score minimum, including for zero tolerance. -/
theorem observedMin_of_covers {xs : List K}
    (h : Covers (Projected.A K (-t) q ((n₀ : ℝ) ^ 3)) xs) :
    observedMin (score K t) xs = some (offset K (-t)) := by
  obtain ⟨z, hz⟩ := Discrete.attained K (-t)
  have hzA : z ∈ Projected.A K (-t) q ((n₀ : ℝ) ^ 3) := by
    rw [Projected.mem_A, hz]
    exact le_add_of_nonneg_right (by positivity)
  exact (observedMin_eq_some _ _).mpr
    ⟨⟨z, h z hzA, hz⟩, fun u _ => offset_le K (-t) u⟩

/-- Correct reconstruction is equivalent to simultaneous coverage. There
is no restriction to histories in the support of the sampling law. -/
theorem table_eq_iff (history : List (Batch N n)) :
    table e M b order t q n₀ w history = Projected.A K (-t) q ((n₀ : ℝ) ^ 3) ↔
      Covers (Projected.A K (-t) q ((n₀ : ℝ) ^ 3)) (collect (one e M b order w) history) := by
  constructor
  · intro he v hv
    rw [← he] at hv
    exact ((mem_table ..).mp hv).1
  · intro h
    have hm := observedMin_of_covers t q n₀ h
    ext v
    constructor
    · intro hv
      obtain ⟨_, a, ha, hc⟩ := (mem_table ..).mp hv
      have eq := Option.some.inj (ha.symm.trans hm)
      rw [eq] at hc
      exact (Projected.mem_A ..).mpr hc
    · intro hv
      exact keep_of_le e M b order t q n₀ w history (h v hv) ((Projected.mem_A ..).mp hv)

variable [NeZero N] (sample : (Fin B → Bool) → Vec n)

/-- Exact failure probability on the actual record law, before applying
any estimate. In particular this equality also holds at zero repetitions. -/
theorem failure_eq_miss (j R : ℕ) :
    eventProb (iidList (batchLaw N j w sample) R)
        {h | table e M b order t q n₀ w h ≠ Projected.A K (-t) q ((n₀ : ℝ) ^ 3)} =
      eventProb (repeated e M b order N j w sample R)
        {ys | ¬ Covers (Projected.A K (-t) q ((n₀ : ℝ) ^ 3)) ys} := by
  rw [repeated_eq_raw, eventProb_map]
  congr 1
  ext h
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, ne_eq, table_eq_iff]

end CVPRelease.Cover
