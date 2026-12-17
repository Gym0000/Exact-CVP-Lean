module

public import CVP.MassCard
public import CVP.NetDepth
public import CVP.UsableLabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Cardinality bounds for both kinds of CVP lists

Near parity classes are charged to the weight of the entire class by pairing
opposite lattice points. In the projections, each individual accepted point
is counted, including points lying in the same parity class.
-/

@[expose] public section
noncomputable section
namespace CVP.ListCard

open CVP.RankGap CVP.ParityMass CVP.ParityMass.Discrete CVP.GaussianMass CVP.MassCard

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s D Δ : ℝ} {x : E}
    (K : AddSubgroup E) {d a w : ℕ}

theorem half_energy (D s : ℝ) (x y : E) :
    energy D s (x + (2:ℝ) • y) =
      energy (D/4) (s/2) ((1/2:ℝ) • x + y) := by
  have eq : x + (2:ℝ) • y = (2:ℝ) • ((1/2:ℝ) • x + y) := by
    rw [smul_add,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]
  rw [eq,energy,energy,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  congr 1
  ring

theorem bucket_half (x : E) (D s : ℝ) :
    bucket K x D s = relative K ((1/2:ℝ) • x) (D/4) (s/2) :=
  tsum_congr fun _ => half_energy ..

omit [InnerProductSpace ℝ E] in
theorem point_charge (hs : 0 < s) (h : ‖x‖^2 ≤ D + Δ)
    (tol : (Real.pi / Real.log 2) * Δ ≤ d*s^2) :
    1 ≤ (2:ℝ)^d * energy D s x := by
  have log := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    energy,← Real.exp_add,Real.one_le_exp_iff]
  rw [div_mul_eq_mul_div,div_le_iff₀ log] at tol
  rw [neg_mul,neg_div,← sub_eq_add_neg,sub_nonneg,div_le_iff₀ (by positivity)]
  linarith only [tol, mul_le_mul_of_nonneg_left h Real.pi_pos.le]

variable [FiniteDimensional ℝ E] [DiscreteTopology K]

/-- Pairing the shifts by 2z and -2z gives one full centered half-width
mass, discounted only by the excess of the chosen point. -/
theorem bucket_lower (hs : 0 < s) (x : E) (D : ℝ) (k : K) :
    energy D s (x + (2:ℝ) • (k:E)) * mass (K:Set E) (s/2) ≤ bucket K x D s := by
  obtain ⟨sm,eq⟩ := (converges K (half_pos hs) ((1/2:ℝ) • x) (D/4)).translate k
  rw [bucket_half,← eq,half_energy]
  exact (centered_from_shift sm).2

theorem class_charge (hs : 0 < s)
    (tol : (Real.pi / Real.log 2) * Δ ≤ d*s^2) {i : Tag K} (hi : i ∈ near K x Δ) :
    mass (K:Set E) (s/2) ≤ (2:ℝ)^d * bucket K (x + representative K i) (offset K x) s := by
  classical
  obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hi).2
  have ep := point_charge hs hk tol
  have p := mass_pos (finite_mass K (half_pos hs))
  have e := mul_le_mul_of_nonneg_right ep p.le
  rw [one_mul,mul_assoc] at e
  exact e.trans (mul_le_mul_of_nonneg_left (bucket_lower K hs _ _ k) (by positivity))

theorem near_card (hs : 0 < s) (hg : logRatio K s ≤ 17*d)
    (hp : ratio K x s ≤ (2:ℝ)^a) (tol : (Real.pi / Real.log 2) * Δ ≤ d*s^2) :
    (near K x Δ).card ≤ 2^(a+18*d) := by
  have p := mass_pos (finite_mass K hs)
  have p' := mass_pos (finite_mass K (half_pos hs))
  have h := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (div_pos p p')).mp hg
  rw [show 17*(d:ℝ) = ((17*d:ℕ):ℝ) by push_cast; rfl,Real.rpow_natCast,div_le_iff₀ p'] at h
  rw [ratio,normalized,div_le_iff₀ p,parity_partition (representatives K) (converges K hs x _)] at hp
  exact finite_mass_card_bound _ (near K x Δ) _ _ a d
    (fun _ => tsum_nonneg fun _ => (energy_pos ..).le) p p' hp h (fun _ hi => class_charge K hs tol hi)

theorem near_card_ceil {b : ℝ} (hs : 0 < s) (hg : logRatio K s ≤ 17*d)
    (hp : ratio K x s ≤ (2:ℝ)^b) (tol : (Real.pi / Real.log 2) * Δ ≤ d*s^2) :
    (near K x Δ).card ≤ 2^(⌈b⌉₊+18*d) := by
  apply near_card K hs hg _ tol
  rw [← Real.rpow_natCast]
  exact hp.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))

/-- The complete set of points in a translated thin shell. -/
def points (K : AddSubgroup E) (x : E) (Δ : ℝ) : Set E :=
  {y | y-x ∈ K ∧ ‖y‖^2 ≤ offset K x + Δ}

theorem projected_card (hs : 0 < s) (hW : mass (K:Set E) s ≤ (2:ℝ)^w)
    (tol : (Real.pi / Real.log 2) * Δ ≤ s^2) (x : E) :
    (points K x Δ).Finite ∧ (points K x Δ).ncard ≤ 2^(rank K+w+1) := by
  let f : K → ℝ := fun y => energy (offset K x) s (x+y)
  have hm := (parity K hs x).2
  rw [ratio, normalized, div_le_iff₀ (mass_pos (finite_mass K hs))] at hm
  obtain ⟨fin,card⟩ := summable_point_card_bound f _ (rank K) w
    (fun _ => (energy_pos ..).le) (converges K hs _ _) hm hW
  let emb := fun y : K => x+(y:E)
  have sub : points K x Δ ⊆ emb '' {y | (1:ℝ)/2 ≤ f y} := by
    intro y hy
    have eq : x + (y-x) = y := by abel
    refine ⟨⟨_,hy.1⟩, ?_, eq⟩
    change (1:ℝ) / 2 ≤ energy (offset K x) s (x+(y-x))
    rw [eq, div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
    simpa using point_charge (d := 1) hs hy.2 (by simpa using tol)
  exact ⟨(fin.image emb).subset sub,
    (Set.ncard_le_ncard sub (fin.image emb)).trans ((Set.ncard_image_le fin).trans card)⟩

/-- No loss from the use of a possibly different integral coordinate
system for the analysis. -/
theorem tag_decomposition (z : K) :
    (z:E) = (representative K (split K z).1:E) + (2:ℝ) • ((split K z).2:E) := by
  simpa only [two_nsmul,two_smul,AddSubgroup.coe_add] using
    congrArg (fun t : K => (t:E)) (split_eq K z).symm

theorem tag_near (z : K) (hz : ‖x+(z:E)‖^2 ≤ offset K x + Δ) :
    (split K z).1 ∈ near K x Δ := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(split K z).2,?_⟩
  rw [add_assoc,← tag_decomposition]
  exact hz

/-- Equality of analysis tags implies a true doubled lattice displacement. -/
theorem tag_difference (y z : K) (h : (split K y).1 = (split K z).1) :
    ∃ v : K, (y:E) - z = (2:ℝ) • (v:E) := by
  refine ⟨(split K y).2 - (split K z).2,?_⟩
  rw [AddSubgroup.coe_sub,smul_sub,tag_decomposition K y,tag_decomposition K z,h,
    add_sub_add_left_eq_sub]

/-- A projected list only discards repeated points. No parity separation
is needed for its length bound. -/
theorem projected_length (hs : 0 < s) (hW : mass (K:Set E) s ≤ (2:ℝ)^w)
    (tol : (Real.pi / Real.log 2) * Δ ≤ s^2)
    (ys : List E) (nd : ys.Nodup) (hy : ∀ y ∈ ys, y ∈ points K x Δ) :
    ys.length ≤ 2^(rank K+w+1) := by
  classical
  obtain ⟨fin,h⟩ := projected_card K hs hW tol x
  have sub : (ys.toFinset : Set E) ⊆ points K x Δ := fun y h => hy y (List.mem_toFinset.mp h)
  rw [← List.toFinset_card_of_nodup nd,← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard sub fin).trans h

section Rational

open CVP.FixedMoves CVP.NearTable CVP.Candidates CVP.MoveGeometry
variable {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {δ : ℚ}
  {L : AddSubgroup (Ambient m)} [DiscreteTopology L]

/-- The negative target in the full ambient space. -/
def origin (t : Fin m → ℚ) : Ambient m := -WithLp.toLp 2 fun i => (t i:ℝ)

theorem translate (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) (c : Fin n → ℤ) :
    origin t + point B c = residual B t c := by
  rw [add_comm,origin,FixedMoves.residual,sub_eq_add_neg]

theorem near_offset (hL : (L:Set (Ambient m)) = lattice B)
    {c : Fin n → ℤ} (hc : Near B t δ c) :
    ‖residual B t c‖^2 ≤ offset L (origin t) + (δ:ℝ) := by
  obtain ⟨v,hv⟩ := attained L (origin t)
  have hv' : (v:Ambient m) ∈ lattice B := hL ▸ v.property
  obtain ⟨z,hz⟩ := hv'
  rw [← hv,← hz,translate,norm_residual_sq,norm_residual_sq]
  exact_mod_cast hc z

/-- The cardinality of any original coefficient list with a near-point
bound and no duplicate parity. This works for any analysis basis of L. -/
theorem coefficient_length (hL : (L:Set (Ambient m)) = lattice B)
    (hB : LinearIndependent ℚ B.col) (xs : List (Fin n → ℤ))
    (nd : (xs.map NearTable.parity).Nodup) (all : ∀ z ∈ xs, Near B t δ z) :
    xs.length ≤ (near L (origin t) (δ:ℝ)).card := by
  classical
  let f : (Fin n → ℤ) → L := fun c =>
    ⟨point B c,show point B c ∈ (L:Set (Ambient m)) by rw [hL]; exact ⟨c,rfl⟩⟩
  let key := fun c => (split L (f c)).1
  have inj : Set.InjOn key (xs.toFinset : Set (Fin n → ℤ)) := by
    intro c hc b hb eq
    obtain ⟨v,hv⟩ := tag_difference L (f c) (f b) eq
    have hvl : (v:Ambient m) ∈ lattice B := hL ▸ v.property
    obtain ⟨u,hu⟩ := hvl
    change point B c - point B b = (2:ℝ) • (v:Ambient m) at hv
    have same : b = move c u := by
      apply residual_injective B t hB
      rw [residual_move,hu,← hv,FixedMoves.residual,FixedMoves.residual]
      abel
    apply List.inj_on_of_nodup_map nd (List.mem_toFinset.mp hc) (List.mem_toFinset.mp hb)
    rw [same]
    funext j
    simp only [NearTable.parity,move]
    omega
  rw [← List.toFinset_card_of_nodup (List.Nodup.of_map _ nd)]
  refine Finset.card_le_card_of_injOn key ?_ inj
  intro c hc
  apply tag_near L (f c)
  change ‖origin t + point B c‖^2 ≤ _
  rw [translate]
  exact near_offset hL (all _ (List.mem_toFinset.mp hc))

/-- Instantiate the deterministic correction at its executable integer depth. All
outputs are measured against the same minimum as the mass estimate. -/
theorem output_length (hL : (L:Set (Ambient m)) = lattice B)
    (hB : LinearIndependent ℚ B.col) {q : ℚ} (hq : 0 < q)
    {us roots : List (Fin n → ℤ)}
    (net : NetDepth.Covered B d q us)
    (hits : ∀ z, Near B t δ z → Cell (lattice B) (3/2) (residual B t z) →
      ∃ u, z + 2 • u ∈ roots ∧ NetMass.Q (Real.sqrt (q:ℝ)) (point B u) ≤ 19*d/3)
    (hδ : 0 ≤ δ) (tol : (Real.pi / Real.log 2) * (δ:ℝ) ≤ d*(q:ℝ))
    (hg : logRatio L (Real.sqrt (q:ℝ)) ≤ 17*d)
    (hp : ratio L (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^a) :
    (output B t us roots (NetDepth.steps B d q + 1) δ).length ≤ 2^(a+18*d) := by
  obtain ⟨nd,_,_,all⟩ := NetDepth.sandwich B d q hB hq net hits hδ tol
  have h : (0:ℝ) < q := by exact_mod_cast hq
  exact (coefficient_length (t := t) (δ := δ) hL hB _ nd (fun z hz => (all z hz).1)).trans
    (near_card L (Real.sqrt_pos.mpr h) hg hp (by rwa [Real.sq_sqrt h.le]))

/-- The additive subgroup of the actual input matrix. -/
def groupOf (B : Matrix (Fin m) (Fin n) ℚ) : AddSubgroup (Ambient m) where
  carrier := lattice B
  zero_mem' := by
    have h := point_sub B 0 0
    rw [sub_zero,sub_self] at h
    exact ⟨0,h⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a - -b,by rw [point_sub,point_neg,sub_neg_eq_add]⟩
  neg_mem' := by
    rintro _ ⟨a,rfl⟩
    exact ⟨-a,point_neg B a⟩

/-- The rational denominator separates distinct images, including in
the rectangular, rank-zero and redundant cases. -/
instance group_discrete (B : Matrix (Fin m) (Fin n) ℚ) : DiscreteTopology (groupOf B) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  apply Metric.isOpen_iff.mpr
  rintro y (rfl : y = x)
  have ep : (0:ℝ) < NetDepth.separation B := by exact_mod_cast NetDepth.separation_pos B
  refine ⟨_,ep,?_⟩
  intro z hz
  change z = y
  have close : ‖(z:Ambient m)-y‖ < NetDepth.separation B := by
    have h0 := Metric.mem_ball.mp hz
    rw [dist_eq_norm,AddSubgroup.coe_norm,AddSubgroup.coe_sub] at h0
    exact h0
  by_contra h
  exact (NetDepth.gap B ((groupOf B).sub_mem z.property y.property)
    (sub_ne_zero.mpr (fun e => h (Subtype.ext e)))).not_gt
      ((sq_lt_sq₀ (norm_nonneg _) ep.le).mpr close)

/-- Deterministic list guarantee on the original rational matrix.
The degree of the mass bound can be real, e.g. 0.59 times the rank. -/
theorem list_guarantee {b : ℝ}
    (hB : LinearIndependent ℚ B.col) {q : ℚ} (hq : 0 < q)
    {us roots : List (Fin n → ℤ)}
    (net : NetDepth.Covered B d q us)
    (hits : ∀ z, Near B t δ z → Cell (lattice B) (3/2) (residual B t z) →
      ∃ u, z + 2 • u ∈ roots ∧ NetMass.Q (Real.sqrt (q:ℝ)) (point B u) ≤ 19*d/3)
    (hδ : 0 ≤ δ) (tol : (Real.pi / Real.log 2) * (δ:ℝ) ≤ d*(q:ℝ))
    (hg : logRatio (groupOf B) (Real.sqrt (q:ℝ)) ≤ 17*d)
    (hp : ratio (groupOf B) (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^b) :
    let S := output B t us roots (NetDepth.steps B d q + 1) δ
    S.length ≤ 2^(⌈b⌉₊+18*d) ∧
    (S.map NearTable.parity).Nodup ∧ (∃ z ∈ S, Closest B t z) ∧
    (∀ z, Near B t δ z → Cell (lattice B) (3/2) (residual B t z) → z ∈ S) ∧
    (∀ z ∈ S, Near B t δ z ∧ Cell (lattice B) 3 (residual B t z)) := by
  exact ⟨output_length (L := groupOf B) rfl hB hq net hits hδ tol hg (hp.trans
    (by rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))),
    NetDepth.sandwich B d q hB hq net hits hδ tol⟩

/-- The hot component calls automatically meet the final list-length guard.
The tolerance is b times the cold squared width, while the sampler uses q. -/
theorem hot_length {c : Parameters.Schedule} (large : Parameters.Large c n)
    (hB : LinearIndependent ℚ B.col) {coldSq q : ℚ} (hc : 0 ≤ coldSq) (hq : 0 < q)
    (order : coldSq ≤ q)
    {us roots : List (Fin n → ℤ)}
    (net : NetDepth.Covered B (Parameters.hot c n) q us)
    (hits : ∀ z, Near B t (Parameters.labels c n * coldSq) z →
      Cell (lattice B) (3/2) (residual B t z) →
      ∃ u, z + 2 • u ∈ roots ∧ NetMass.Q (Real.sqrt (q:ℝ)) (point B u) ≤
        19*(Parameters.hot c n:ℝ)/3)
    (hg : logRatio (groupOf B) (Real.sqrt (q:ℝ)) ≤ 17*(Parameters.hot c n:ℝ))
    (hp : ratio (groupOf B) (origin t) (Real.sqrt (q:ℝ)) ≤ Parameters.threshold n) :
    (output B t us roots (NetDepth.steps B (Parameters.hot c n) q + 1)
      (Parameters.labels c n * coldSq)).length ≤ 2^Parameters.limit n := by
  have hδ : (0:ℚ) ≤ Parameters.labels c n * coldSq := by positivity
  have tol : (Real.pi / Real.log 2) * ((Parameters.labels c n * coldSq:ℚ):ℝ) ≤
      (Parameters.hot c n:ℝ)*(q:ℝ) := by
    rw [Rat.cast_mul,Rat.cast_natCast,← mul_assoc]
    exact mul_le_mul large.tolerance (by exact_mod_cast order)
      (by exact_mod_cast hc) (Nat.cast_nonneg _)
  have bound : ratio (groupOf B) (origin t) (Real.sqrt (q:ℝ)) ≤ (2:ℝ)^Parameters.table n := by
    rw [← Real.rpow_natCast]
    exact hp.trans (Parameters.expTwo_le (Parameters.table_round n).1)
  exact Parameters.list_cap large
    (output_length (L := groupOf B) rfl hB hq net hits hδ tol hg bound)

end Rational

end CVP.ListCard
