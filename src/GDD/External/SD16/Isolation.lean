module

public import GDD.External.SD16.IsolationProbability

/-! # Isolation of short directions for every choice among tied shortest vectors -/

public section

namespace GDD.External.SD16

open GDD.Lattice

variable {n p : ℕ}

/-- Exact shortest-vector replies, allowing every tied shortest vector. -/
structure IsShortest (L : Submodule ℤ (E n)) (w : E n) : Prop where
  mem : w ∈ L
  ne_zero : w ≠ 0
  minimal : ∀ v ∈ L, v ≠ 0 → ‖w‖ ≤ ‖v‖

lemma IsShortest.norm_eq {L : Submodule ℤ (E n)} {w : E n} (h : IsShortest L w) :
    ‖w‖ = firstMinimum L := by
  refine le_antisymm ?_ (GFH.firstMinimum_le_norm h.mem h.ne_zero)
  rw [firstMinimum_eq_sInf]
  have hs : {r : ℝ | ∃ v ∈ L, v ≠ 0 ∧ r = ‖v‖}.Nonempty :=
    ⟨‖w‖, w, h.mem, h.ne_zero, rfl⟩
  apply le_csInf hs
  rintro _ ⟨v, hv, hv₀, rfl⟩
  exact h.minimal v hv hv₀

lemma primeKernelBasis_shortest_exists [Fact p.Prime] (B : Basis n) (hn : 1 ≤ n)
    (z : GFH.Residues n p) : ∃ w : E n, IsShortest (kernelLattice B z) w := by
  let B' := primeKernelBasis B z
  obtain ⟨w, hm, hnz, hmin⟩ :=
    GFH.firstMinimum_attained B'.points (GFH.basis_has_nonzero_point B' hn)
  change ‖w‖ = firstMinimum (primeKernelBasis B z).points at hmin
  change w ∈ (primeKernelBasis B z).points at hm
  rw [primeKernelBasis_points] at hm hmin
  exact ⟨w, hm, hnz, fun v hv hz => hmin.le.trans (GFH.firstMinimum_le_norm hv hz)⟩

/-- The output direction of a query, taken with respect to the original basis. -/
noncomputable def replyDirection (B : Basis n) {z : GFH.Residues n p} {w : E n}
    (hw : IsShortest (kernelLattice B z) w) : Direction n :=
  primitiveCore B w (kernelLattice_le B z hw.mem) hw.ne_zero

lemma norm_replyDirection_le (B : Basis n) {z : GFH.Residues n p} {w : E n}
    (hw : IsShortest (kernelLattice B z) w) : ‖B.point (replyDirection B hw).val‖ ≤ ‖w‖ :=
  norm_primitiveCore_le B (kernelLattice_le B z hw.mem) hw.ne_zero

/-- The joint event that the raw reply passes the squared-length test and has core `y`. -/
@[expose] noncomputable def directionEvent (B : Basis n) (r : ℝ)
    (choice : GFH.Residues n p → E n) (hchoice : ∀ z, IsShortest (kernelLattice B z) (choice z))
    (y : Direction n) : Set (GFH.Residues n p) :=
  {z | ‖choice z‖ ^ 2 ≤ r ^ 2 ∧ replyDirection B (hchoice z) = y}

/-- The length-hit event depends only on the queried kernel lattices. -/
@[expose] noncomputable def hitEvent (B : Basis n) (p : ℕ) (r : ℝ) : Set (GFH.Residues n p) :=
  {z | firstMinimum (kernelLattice B z) ≤ r}

lemma reply_sq_le_iff (B : Basis n) {z : GFH.Residues n p} {w : E n}
    (hw : IsShortest (kernelLattice B z) w) {r : ℝ} (hr : 0 ≤ r) :
    ‖w‖ ^ 2 ≤ r ^ 2 ↔ z ∈ hitEvent B p r := by
  change ‖w‖ ^ 2 ≤ r ^ 2 ↔ firstMinimum (kernelLattice B z) ≤ r
  rw [← hw.norm_eq, sq_le_sq₀ (norm_nonneg _) hr]

lemma directionEvent_disjoint (B : Basis n) (r : ℝ) (choice : GFH.Residues n p → E n)
    (hchoice : ∀ z, IsShortest (kernelLattice B z) (choice z)) :
    Pairwise (fun y y' => Disjoint (directionEvent B r choice hchoice y)
      (directionEvent B r choice hchoice y')) := by
  intro y y' hne
  rw [Set.disjoint_left]
  intro z hz hz'
  exact hne (hz.2.symm.trans hz'.2)

lemma hitEvent_eq_biUnion (B : Basis n) {r : ℝ} (hr : 0 ≤ r)
    (choice : GFH.Residues n p → E n) (hc : ∀ z, IsShortest (kernelLattice B z) (choice z)) :
    hitEvent B p r = ⋃ y ∈ directionBall B r, directionEvent B r choice hc y := by
  ext z
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro hz
    have hs := (reply_sq_le_iff B (hc z) hr).mpr hz
    refine ⟨replyDirection B (hc z), (mem_directionBall B r _).mpr ?_, hs, rfl⟩
    exact (norm_primitiveCore_le B _ _).trans ((sq_le_sq₀ (norm_nonneg _) hr).mp hs)
  · rintro ⟨y, _, hy⟩
    exact (reply_sq_le_iff B (hc z) hr).mp hy.1

section Prime

variable [Fact p.Prime]

/-- A primitive vector has nonzero coordinates modulo a prime. -/
lemma primitive_reduce_ne_zero {x : Coeff n} (hx : IsPrimitive x) : GFH.reduce n p x ≠ 0 := by
  intro h
  obtain ⟨y, hy⟩ := (GFH.reduce_eq_zero_iff x).mp h
  have hd : (p : ℤ) ∣ (1 : ℤ) := by
    change Finset.univ.gcd x = 1 at hx
    rw [← hx, hy]
    exact Finset.dvd_gcd fun i _ => ⟨y i, rfl⟩
  have := Int.natAbs_dvd_natAbs.mpr hd
  have hp := (Fact.out : p.Prime).two_le
  simp at this
  omega

/-- A direction survives exactly when its dot product with the query vector vanishes. -/
@[expose] def survives (y : Direction n) (z : GFH.Residues n p) : Prop :=
  GFH.dot (GFH.reduce n p y.val) z = 0

lemma survives_iff (B : Basis n) (y : Direction n) (z : GFH.Residues n p) :
    survives y z ↔ B.point y.val ∈ kernelLattice B z := by
  rw [point_mem_kernelLattice, kernelCongruence_eq_dot]
  rfl

lemma uniformProb_survives (y : Direction n) :
    uniformProb {z : GFH.Residues n p | survives y z} = 1 / (p : ℝ) :=
  uniformProb_dot_zero (primitive_reduce_ne_zero y.property.1)

lemma uniformProb_survives_pair (y y' : Direction n)
    (h : ∀ a : ZMod p, a • GFH.reduce n p y.val ≠ GFH.reduce n p y'.val) :
    uniformProb {z : GFH.Residues n p | survives y z ∧ survives y' z} = 1 / (p : ℝ) ^ 2 :=
  uniformProb_dot_pair_zero (primitive_reduce_ne_zero y.property.1) h

/-- Below `p λ₁`, any short nonzero vector in the kernel has its primitive core in the kernel. -/
lemma primitiveCore_survives_of_short (B : Basis n) {z : GFH.Residues n p} {r : ℝ}
    (hp : r < (p : ℝ) * firstMinimum B.points) {w : E n} (hw : w ∈ kernelLattice B z)
    (hw₀ : w ≠ 0) (hr : ‖w‖ ≤ r) : survives (primitiveCore B w (kernelLattice_le B z hw) hw₀) z := by
  let y := primitiveCore B w (kernelLattice_le B z hw) hw₀
  obtain ⟨a, ha, hfac⟩ := primitiveCore_factor B (kernelLattice_le B z hw) hw₀
  have hmul : (a : ZMod p) * kernelCongruence z y.val = 0 := by
    have h := point_zsmul B a y.val
    rw [← hfac] at h
    rw [← h, point_mem_kernelLattice, map_smul] at hw
    simpa only [zsmul_eq_mul] using hw
  rw [survives_iff B, point_mem_kernelLattice]
  rcases mul_eq_zero.mp hmul with he | he
  · obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
    have hb₀ : b ≠ 0 := by intro h; exact ha (by simp [hb, h])
    have hpabs : (p : ℝ) ≤ |(a : ℝ)| := by
      rw [hb, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
      exact le_mul_of_one_le_right (Nat.cast_nonneg p) (abs_cast_int_ge_one hb₀)
    have hmin := GFH.firstMinimum_le_norm (B.point_mem y.val)
      ((point_ne_zero_iff B _).mpr (primitive_ne_zero y.property.1))
    have hnorm : ‖w‖ = |(a : ℝ)| * ‖B.point y.val‖ := by
      rw [hfac, ← point_zsmul, norm_point_zsmul]
    exact (hp.not_ge (calc
      (p : ℝ) * firstMinimum B.points ≤ (p : ℝ) * ‖B.point y.val‖ :=
        mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg p)
      _ ≤ |(a : ℝ)| * ‖B.point y.val‖ := mul_le_mul_of_nonneg_right hpabs (norm_nonneg _)
      _ = ‖w‖ := hnorm.symm
      _ ≤ r := hr)).elim
  · exact he

/-- A short exact reply is the core itself up to its sign, since that core survives. -/
lemma reply_eq_core_or_neg (B : Basis n) {z : GFH.Residues n p} {r : ℝ}
    (hp : r < (p : ℝ) * firstMinimum B.points) {w : E n} (hw : IsShortest (kernelLattice B z) w)
    (hr : ‖w‖ ≤ r) : w = B.point (replyDirection B hw).val ∨ w = -B.point (replyDirection B hw).val := by
  let y := replyDirection B hw
  have hy := (survives_iff B y z).mp (primitiveCore_survives_of_short B hp hw.mem hw.ne_zero hr)
  have hy₀ := (point_ne_zero_iff B _).mpr (primitive_ne_zero y.property.1)
  obtain ⟨a, ha, he⟩ := primitiveCore_factor B (kernelLattice_le B z hw.mem) hw.ne_zero
  change w = a • B.point y.val at he
  have hmin := hw.minimal _ hy hy₀
  rw [he, ← point_zsmul, norm_point_zsmul] at hmin
  have hab : |(a : ℝ)| = 1 := le_antisymm
    (le_of_mul_le_mul_right (by simpa only [one_mul] using hmin :
      |(a : ℝ)| * ‖B.point y.val‖ ≤ 1 * ‖B.point y.val‖) (norm_pos_iff.mpr hy₀))
    (abs_cast_int_ge_one ha)
  have h : |a| = 1 := by exact_mod_cast hab
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h with h | h
  · exact Or.inl (by simpa [h] using he)
  · exact Or.inr (by simpa [h] using he)

/-- The event of a length hit with a prescribed direction has its two-sided bound whenever
that direction has independent residues from each of its competitors. -/
theorem one_direction_of_no_collision (B : Basis n) {r : ℝ} (hr : 0 ≤ r)
    (hp : r < (p : ℝ) * firstMinimum B.points)
    (choice : GFH.Residues n p → E n) (hc : ∀ z, IsShortest (kernelLattice B z) (choice z))
    {y : Direction n} (hy : y ∈ directionBall B r)
    (hcross : ∀ y' ∈ (directionBall B r).erase y,
      ∀ a : ZMod p, a • GFH.reduce n p y.val ≠ GFH.reduce n p y'.val) :
    1 / (p : ℝ) - ((directionCount B r : ℝ) - 1) / (p : ℝ) ^ 2 ≤
      uniformProb (directionEvent B r choice hc y) ∧
    uniformProb (directionEvent B r choice hc y) ≤ 1 / (p : ℝ) := by
  classical
  let Sy : Set (GFH.Residues n p) := {z | survives y z}
  let bad (y' : Direction n) : Set (GFH.Residues n p) := {z | survives y z ∧ survives y' z}
  let others := (directionBall B r).erase y
  let T := ⋃ y' ∈ others, bad y'
  have hT : T ⊆ Sy := by
    intro z hz
    simp only [T, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨_, _, h⟩ := hz
    exact h.1
  have hsub : Sy \ T ⊆ directionEvent B r choice hc y := by
    intro z hz
    have hyp : B.point y.val ∈ kernelLattice B z := (survives_iff B y z).mp hz.1
    have hyn := (point_ne_zero_iff B _).mpr (primitive_ne_zero y.property.1)
    have hs := (hc z).minimal _ hyp hyn |>.trans ((mem_directionBall B r y).mp hy)
    refine ⟨(sq_le_sq₀ (norm_nonneg _) hr).mpr hs, ?_⟩
    by_contra! hne
    have hrd : replyDirection B (hc z) ∈ others := Finset.mem_erase.mpr ⟨hne,
      (mem_directionBall B r _).mpr ((norm_primitiveCore_le B _ _).trans hs)⟩
    have hsurv := primitiveCore_survives_of_short B hp (hc z).mem (hc z).ne_zero hs
    exact hz.2 (Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hrd, hz.1, hsurv⟩⟩)
  have hTprob : uniformProb T ≤ (↑(directionCount B r) - 1) / (p : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ y' ∈ others, uniformProb (bad y') := uniformProb_biUnion_le _ _
      _ = _ := by
        rw [Finset.sum_congr rfl (fun y' hy' => uniformProb_survives_pair y y' (hcross y' hy'))]
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hy, directionCount]
        rw [Nat.cast_sub (Finset.card_pos.mpr ⟨y, hy⟩), Nat.cast_one]
        ring
  have hupper : directionEvent B r choice hc y ⊆ Sy := by
    intro z hz
    have hs := primitiveCore_survives_of_short B hp (hc z).mem (hc z).ne_zero
      ((sq_le_sq₀ (norm_nonneg _) hr).mp hz.1)
    change survives (replyDirection B (hc z)) z at hs
    rwa [hz.2] at hs
  have hSy : uniformProb Sy = 1 / (p : ℝ) := uniformProb_survives y
  refine ⟨?_, (uniformProb_mono hupper).trans_eq hSy⟩
  calc
    _ ≤ uniformProb (Sy \ T) := by rw [uniformProb_sdiff hT, hSy]; linarith only [hTprob]
    _ ≤ _ := uniformProb_mono hsub

/-- Summing the disjoint joint events bounds the probability of a length hit. -/
theorem hit_probability_of_one_direction (B : Basis n) {r : ℝ} (hr : 0 ≤ r)
    (choice : GFH.Residues n p → E n) (hc : ∀ z, IsShortest (kernelLattice B z) (choice z))
    (h : ∀ y ∈ directionBall B r,
      1 / (p : ℝ) - ((directionCount B r : ℝ) - 1) / (p : ℝ) ^ 2 ≤
        uniformProb (directionEvent B r choice hc y) ∧
      uniformProb (directionEvent B r choice hc y) ≤ 1 / (p : ℝ)) :
    (directionCount B r : ℝ) / p - (directionCount B r : ℝ) * ((directionCount B r : ℝ) - 1) / (p : ℝ) ^ 2 ≤
      uniformProb (hitEvent B p r) ∧ uniformProb (hitEvent B p r) ≤ (directionCount B r : ℝ) / p := by
  rw [hitEvent_eq_biUnion B hr choice hc, uniformProb_biUnion_eq _ _
    (fun _ _ _ _ hy => directionEvent_disjoint B r choice hc hy)]
  constructor
  · have hsum := Finset.sum_le_sum (fun y hy => (h y hy).1)
    rw [Finset.sum_const, nsmul_eq_mul, ← directionCount] at hsum
    refine le_trans (le_of_eq ?_) hsum
    ring
  · calc
      _ ≤ ∑ _y ∈ directionBall B r, (1 : ℝ) / p := Finset.sum_le_sum (fun y hy => (h y hy).2)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← directionCount]; ring

end Prime

end GDD.External.SD16

namespace GDD.External.SD16

open GDD.Lattice

theorem replyDirection_eq {n p : ℕ} (B : Basis n) {z : GFH.Residues n p} {w : E n}
    (h : IsShortest (kernelLattice B z) w) :
    replyDirection B h = primitiveCore B w (kernelLattice_le B z h.mem) h.ne_zero := by
  rfl

end GDD.External.SD16
