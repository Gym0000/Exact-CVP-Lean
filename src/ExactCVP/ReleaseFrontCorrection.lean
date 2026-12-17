import ExactCVP.ReleaseFrontMany

/-!
# The rational correction caller

Only the near points in the inner cell are required. They have distinct
parity tags, so the proof can build its target table from the input alone.
The algorithm never enumerates that table.
-/

noncomputable section
namespace CVPRelease.Front

open CVP CVP.IntegerAveraging CVP.BinaryFiber CVP.FixedMoves CVP.MoveGeometry
open CVP.NearTable CVP.ListCard CVP.ParityMass CVP.GaussianMass CVP.NetMass
open CVPBase.Distance GDD.Prob CVP.Candidates

variable {p n d m N k w a₀ B R u : ℕ} {A : Matrix (Fin p) (Fin n) ℚ}
    {t : Fin p → ℚ} {q δ : ℚ} {s : ℝ} (b : groupOf A ≃+ Vec n)

/-- The real target, with sign chosen so that the translate is origin t. -/
def target (t : Fin p → ℚ) : Ambient p := WithLp.toLp 2 fun i => (t i:ℝ)

/-- The exact root premise of the integer-depth correction theorem. -/
def Ready (A : Matrix (Fin p) (Fin n) ℚ) (t : Fin p → ℚ) (q δ : ℚ) (d : ℕ)
    (xs : List (Vec n)) : Prop :=
  ∀ z, Near A t δ z → Cell (lattice A) (3/2) (residual A t z) →
    ∃ c, z + (2:ℕ) • c ∈ xs ∧ Q (Real.sqrt (q:ℝ)) (point A c) ≤ 19*d/3

/-- Only the decoding of the supplied integral coordinates has to agree
with the matrix. Such coordinates exist by Grid.matrix_coords. -/
theorem hit_coord (hb : ∀ z, (b.symm z : Ambient p) = point A z)
    {z : Vec n} {xs : List (Vec n)} (hit : Hit b (b.symm z) s d xs) :
    ∃ c, z + (2:ℕ) • c ∈ xs ∧ Q s (point A c) ≤ 19*d/3 := by
  obtain ⟨y, hy, a, eq, small⟩ := hit
  rw [AddEquiv.apply_symm_apply] at eq
  refine ⟨b a, eq ▸ hy, ?_⟩
  rwa [← hb, AddEquiv.symm_apply_apply]

/-- A finite table of all inner targets, with both the rank and mass bounds.
Its use of the parity split is confined to the proof. -/
theorem inner_table (hA : LinearIndependent ℚ A.col)
    (hb : ∀ z, (b.symm z : Ambient p) = point A z)
    (hs : 0 < s) (upper : logRatio (groupOf A) s ≤ 17*(d:ℝ))
    (budget : ratio (groupOf A) (origin t) s ≤ (2:ℝ)^a₀)
    (tol : (Real.pi / Real.log 2) * (δ:ℝ) ≤ d*s^2) :
    ∃ T : Finset (groupOf A), T.card ≤ 2^(min n (a₀+18*d)) ∧
      (∀ v ∈ T, Neighborhood.excess (offset (groupOf A) (origin t)) s (origin t + v) ≤ d) ∧
      ∀ z, Near A t δ z → Cell (lattice A) (3/2) (residual A t z) → b.symm z ∈ T := by
  classical
  let S : Set (groupOf A) := {v | Near A t δ (b v) ∧
    Cell (lattice A) (3/2) (residual A t (b v))}
  let tag := fun v : groupOf A => (Discrete.split (groupOf A) v).1
  let tags := Discrete.near (groupOf A) (origin t) (δ:ℝ)
  have dist (v : groupOf A) (hv : v ∈ S) :
      ‖origin t + (v:Ambient p)‖^2 ≤ offset (groupOf A) (origin t) + (δ:ℝ) := by
    have e : (v:Ambient p) = point A (b v) := by rw [← hb, AddEquiv.symm_apply_apply]
    rw [e, translate]
    exact near_offset (L:=groupOf A) rfl hv.1
  have into : Set.MapsTo tag S (tags : Set _) := fun v hv => tag_near _ v (dist v hv)
  have inj : Set.InjOn tag S := by
    intro v hv y hy eq
    have same : parity (b v) = parity (b y) := by
      have diff : v - y = (2:ℕ) • ((Discrete.split (groupOf A) v).2 -
          (Discrete.split (groupOf A) y).2) := by
        change (Discrete.split _ v).1 = (Discrete.split _ y).1 at eq
        calc
          _ = (Discrete.representative _ (Discrete.split _ v).1 +
                (2:ℕ) • (Discrete.split _ v).2) -
              (Discrete.representative _ (Discrete.split _ y).1 +
                (2:ℕ) • (Discrete.split _ y).2) := by rw [Discrete.split_eq, Discrete.split_eq]
          _ = _ := by rw [eq, add_sub_add_left_eq_sub, smul_sub]
      exact (digits_eq_iff 2 _ _).mpr ⟨b ((Discrete.split _ v).2 - (Discrete.split _ y).2),
        by rw [← map_sub, diff, map_nsmul]⟩
    apply b.injective
    rcases le_total (squared A t (b v)) (squared A t (b y)) with le | le
    · exact inner_unique hA hy.2 same le
    · exact (inner_unique hA hv.2 same.symm le).symm
  have fin : S.Finite := Set.Finite.of_injOn into inj (Finset.finite_toSet tags)
  refine ⟨fin.toFinset, ?_, ?_, ?_⟩
  · have tags_card : tags.card ≤ 2^n := by
      refine (Finset.card_le_univ tags).trans_eq ?_
      rw [Discrete.card_tags, Grid.rank_of_coords _ b]
    have mass_card : tags.card ≤ 2^(a₀+18*d) := near_card _ hs upper budget tol
    refine (Finset.card_le_card_of_injOn tag (t:=tags) ?_ ?_).trans ?_
    · rwa [Set.Finite.coe_toFinset]
    · rwa [Set.Finite.coe_toFinset]
    · rcases le_total n (a₀+18*d) with h | h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
  · intro v hv
    have le := dist v (fin.mem_toFinset.mp hv)
    have log := Real.log_pos (by norm_num : (1:ℝ) < 2)
    rw [Neighborhood.excess, div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (by linarith only [le] :
      ‖origin t + (v:Ambient p)‖^2 - offset (groupOf A) (origin t) ≤ (δ:ℝ))
        (by positivity)).trans tol
  · intro z hz hc
    exact fin.mem_toFinset.mpr (by simp only [S, Set.mem_ofPred_eq, AddEquiv.apply_symm_apply]
                                   exact ⟨hz, hc⟩)

/-- The deterministic conclusion holds for every move list satisfying the
actual net condition, including lists selected after the roots are observed. -/
def Correct (A : Matrix (Fin p) (Fin n) ℚ) (t : Fin p → ℚ) (q δ : ℚ) (d a₀ : ℕ)
    (xs : List (Vec n)) : Prop :=
  ∀ us, NetDepth.Covered A d q us →
    let S := NearTable.output A t us xs (NetDepth.steps A d q + 1) δ
    S.length ≤ 2^(a₀+18*d) ∧
    (S.map parity).Nodup ∧ (∃ z ∈ S, Closest A t z) ∧
    (∀ z, Near A t δ z → Cell (lattice A) (3/2) (residual A t z) → z ∈ S) ∧
    (∀ z ∈ S, Near A t δ z ∧ Cell (lattice A) 3 (residual A t z))

theorem Ready.correct {xs : List (Vec n)} (hits : Ready A t q δ d xs)
    (hA : LinearIndependent ℚ A.col) (hq : 0 < q) (hδ : 0 ≤ δ)
    (tol : (Real.pi / Real.log 2) * (δ:ℝ) ≤ d*(q:ℝ))
    (upper : logRatio (groupOf A) (Real.sqrt (q:ℝ)) ≤ 17*(d:ℝ))
    (budget : ratio (groupOf A) (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^a₀) :
    Correct A t q δ d a₀ xs := by
  intro us net
  exact ⟨ListCard.output_length (L:=groupOf A) rfl hA hq net hits hδ tol upper budget,
    NetDepth.sandwich A d q hA hq net hits hδ tol⟩

variable (e : groupOf A ≃+ ((Fin (15*d) ⊕ Fin m) → ℤ))
    (order : Fin n ≃ Fin (15*d) ⊕ Fin m) (sample : Sampler d m n B) [NeZero N]

/-- End-to-end original-lattice call. No table, cardinality, hit, or choice
of good matrix is supplied by the consumer. -/
theorem correction (hA : LinearIndependent ℚ A.col)
    (hb : ∀ z, (b.symm z : Ambient p) = point A z)
    (hq : 0 < q) (hδ : 0 ≤ δ) (tol : (Real.pi / Real.log 2) * (δ:ℝ) ≤ d*(q:ℝ))
    (reps : 32*(min n (a₀+18*d)+u) ≤ R)
    (hk : 3 ≤ k) (hN : N = 4^(k+1))
    (hw : (2*(k+1)+1)*(k+1)+4 ≤ w) (hd : 8*(k+1+1) ≤ d)
    (lower : 16*(d:ℝ) ≤ logRatio (groupOf A) (Real.sqrt (q:ℝ)))
    (upper : logRatio (groupOf A) (Real.sqrt (q:ℝ)) ≤ 17*(d:ℝ))
    (budget : ratio (groupOf A) (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^a₀)
    (prec : Precise (s:=Real.sqrt (q:ℝ)) e b (target t) sample (Real.sqrt_pos.mpr (by exact_mod_cast hq)) k w) :
    1 - Real.exp (-(u:ℝ)) ≤ eventProb (iidList (trial N k w sample) R)
      {h | let xs := roots e b order a₀ w h
           xs.length ≤ R * cap a₀ d w ∧ Ready A t q δ d xs ∧ Correct A t q δ d a₀ xs} := by
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  have hs := Real.sqrt_pos.mpr qp
  obtain ⟨T, card, small, required⟩ := inner_table b hA hb hs upper budget
    (δ:=δ) (by rwa [Real.sq_sqrt qp.le])
  refine (coverage e b order (target t) sample T card reps hk hN hw hd hs lower upper
    budget small prec).trans (eventProb_mono _ ?_)
  intro h ok
  have ready : Ready A t q δ d (roots e b order a₀ w h) :=
    fun z hz hc => hit_coord b hb (ok.2 _ (required z hz hc))
  exact ⟨ok.1, ready, ready.correct hA hq hδ tol upper budget⟩

end CVPRelease.Front
