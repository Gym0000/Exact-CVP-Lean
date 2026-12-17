import ExactCVP.ReleaseNetTape
import ExactCVP.ReleaseLists

/-!
# Movement nets and lists for a service with arbitrary errors

The only condition on the reply distribution is a lower bound on its mass
of shortest coefficients for each legal query. Each trial uses a fresh
tape of public length. Gaussian widths and centers enter only the proof.

* `program_law` identifies the movement driver with `sample` on ordered fair bits.
* `useful` and `sample_failure` transfer the rank bound to a clipped net.
* `shared_stream` and `cold_hot_grid` give simultaneous prefix guarantees.
* `joint_from_prefix` keeps both nets and the list on one history.
* `build_from_service` gives the original list guarantee for this marginal.
-/

namespace CVPRelease.RobustNet

open CVP CVP.FixedMoves CVP.ListCard CVP.RankGap CVP.GaussianMass CVP.NetMass
open GDD.Prob

private theorem two_failures (k : ℕ) :
    1 / (2 : ℝ)^(k+2) + 1 / (2 : ℝ)^(k+2) = 1 / (2 : ℝ)^(k+1) := by
  rw [pow_succ (2 : ℝ) (k+1), ← add_div]
  ring

section Net

variable {m n : ℕ} (A : Spec.Basis m n) (K : NetTape.Service m n)

private def trials {M : Type → Type} [Monad M] {α : Type} (action : M α) :
    ℕ → M (List α)
  | 0 => pure []
  | i+1 => action >>= fun x => List.cons x <$> trials action i

/-- Repeat the host action in order and clip the resulting list. The tape
action is run afresh at each step. The service is invoked only when the
corresponding plan requests it. Neither a target nor a width is supplied. -/
def program {M : Type → Type} [Monad M] (u d k : ℕ)
    (tape : M (NetTape.Tape n (Moves.height A u)))
    (service : Spec.Basis m n → M (Spec.Coeff n)) : M (List (Spec.Coeff n)) :=
  let H := Moves.height A u
  let draw := tape >>= fun bits => NetTape.program A H bits pure Functor.map service
  Moves.keep A u <$> trials draw (Moves.repetitions H d k)

private theorem trials_pmf {α : Type} (μ : PMF α) (R : ℕ) :
    trials μ R = iidList μ R := by
  induction R with
  | zero =>
    rw [trials, iidList_zero]
    rfl
  | succ i ih =>
    rw [trials, iidList_succ, ih]
    rfl

/-- The actual trial, including padding, pivot rejection and the optional call.
All the host randomness is in a single ordered string of fair bits. -/
theorem draw_eq_program (H : ℕ) :
    NetTape.draw A K H =
      (Draw.fairBits (NetTape.length n H)).bind fun bits =>
        NetTape.program A H bits PMF.pure PMF.map K := by
  rw [Draw.fairBits_uniform, NetTape.draw, PMF.bind_map]
  rfl

/-- One fresh tape and independent service randomness per entry. -/
noncomputable def stream (u R : ℕ) : PMF (List (Spec.Coeff n)) :=
  iidList (NetTape.draw A K (Weak.height A u)) R

/-- The public radius exponent fixes both the height and the clipping test.
The rank budget and confidence affect only the number of entries. -/
noncomputable def sample (u d k : ℕ) : PMF (List (Spec.Coeff n)) :=
  (stream A K u (Moves.repetitions (Weak.height A u) d k)).map (Moves.keep A u)

/-- The exact experiment with the height computed from the input fields. -/
theorem sample_eq (u d k : ℕ) :
    let H := Moves.height A u
    sample A K u d k =
      (iidList ((Draw.fairBits (NetTape.length n H)).bind fun bits =>
        NetTape.program A H bits PMF.pure PMF.map K)
        (Moves.repetitions H d k)).map (Moves.keep A u) := by
  simp only [Moves.height_eq, ← draw_eq_program, sample, stream]

/-- The driver with a fair tape action and the actual service has exactly
the net distribution, including erroneous replies and rejected plans. -/
theorem program_law (u d k : ℕ) :
    program A u d k (Draw.fairBits (NetTape.length n (Moves.height A u))) K =
      sample A K u d k := by
  rw [sample_eq, program, PMF.monad_map_eq_map, trials_pmf]
  rfl

variable (hK : ∀ Q : Spec.Basis m n, 0 < n → LinearIndependent ℚ Q.col →
    (2 : ℝ) / 3 ≤ eventProb (K Q) {c | Spec.Shortest Q c})
    (hA : LinearIndependent ℚ A.col)

include hK hA in
/-- The public height covers every nonzero point in the closed cutoff ball. -/
theorem rank_bound (u : ℕ) (x : Ambient m) (hx : x ∈ lattice A) (hne : x ≠ 0)
    (hu : ‖x‖ ≤ (2 : ℝ)^u) :
    let H := Weak.height A u
    1 / ((Weak.tax H : ℝ) * Mixture.coeffCount (point A) x) ≤
      ((NetTape.draw A K H).map (point A) x).toReal := by
  intro H
  rw [← eventProb_singleton, eventProb_map]
  exact NetTape.service_point_rank A hA K hK hx hne H (Rect.ball_count A hA u hx hne hu)

include hA in
/-- All coefficients up to the given norm have at least the given weight.
Summing in lattice coordinates also proves that the count is positive. -/
private theorem gaussian_rank {σ : ℝ} (hs : 0 < σ) (x : groupOf A) :
    weight σ (x : Ambient m) / mass (groupOf A : Set (Ambient m)) σ ≤
      1 / (Mixture.coeffCount (point A) x : ℝ) := by
  obtain ⟨b, hb⟩ := Grid.matrix_coords A hA
  let B := {c | ‖point A c‖ ≤ ‖(x : Ambient m)‖}
  let w := fun c => weight σ (point A c)
  have sum : Summable w := by
    have ht : Summable (fun y : groupOf A => weight σ (y : Ambient m)) := finite_mass _ hs
    exact (ht.comp_injective b.symm.injective).congr fun i => congrArg (weight σ) (hb i)
  have total : (∑' c, w c) = mass (groupOf A : Set (Ambient m)) σ := by
    refine Eq.trans ?_ (b.symm.toEquiv.tsum_eq (fun y : groupOf A => weight σ (y : Ambient m)))
    exact tsum_congr fun i => congrArg (weight σ) (hb i).symm
  have lo (c) (hc : c ∈ B) : weight σ (x : Ambient m) ≤ w c := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) hc 2)
      (neg_nonpos.mpr Real.pi_pos.le)
  have small := sum.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (weight_pos σ (x : Ambient m)))
  have fin : B.Finite := (Filter.mem_cofinite.mp small).subset fun c hc => not_lt.mpr (lo c hc)
  have pos : 0 < B.ncard := (Set.ncard_pos fin).mpr
    ⟨0, by change ‖point A 0‖ ≤ _; rw [Rect.point_zero, norm_zero]; exact norm_nonneg _⟩
  change _ ≤ 1 / (B.ncard : ℝ)
  rw [div_le_div_iff₀ (mass_pos (finite_mass _ hs)) (Nat.cast_pos.mpr pos), one_mul,
    Set.ncard_eq_toFinset_card _ fin, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  exact (Finset.sum_le_sum fun c hc => lo c (fin.mem_toFinset.mp hc)).trans
    ((sum.sum_le_tsum _ fun _ _ => (weight_pos ..).le).trans_eq total)

include hK hA in
/-- One fixed law dominates Gaussian atoms simultaneously for every positive
width on the nonzero part of the cutoff ball. -/
theorem gaussian_atom (u : ℕ) {σ : ℝ} (hs : 0 < σ) (x : groupOf A)
    (hne : (x : Ambient m) ≠ 0) (hu : ‖(x : Ambient m)‖ ≤ (2 : ℝ)^u) :
    let H := Weak.height A u
    weight σ (x : Ambient m) / mass (groupOf A : Set (Ambient m)) σ ≤
      (Weak.tax H : ℝ) * ((NetTape.draw A K H).map (point A) x).toReal := by
  intro H
  have ht : (0 : ℝ) < Weak.tax H := Nat.cast_pos.mpr (Weak.tax_pos _)
  refine (gaussian_rank A hA hs x).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rank_bound A K hK hA u x x.property hne hu) ht.le)
  rw [mul_comm (Weak.tax H : ℝ) (Mixture.coeffCount _ _ : ℝ), ← div_div, mul_div_cancel₀ _ ht.ne']

include hK hA in
/-- Sum the atom bound over a set of lattice points, counting each image once.
The reply kernel can have infinite support. -/
theorem gaussian_set (u : ℕ) {σ : ℝ} (hs : 0 < σ) (U : Set (groupOf A))
    (nonzero : ∀ x ∈ U, (x : Ambient m) ≠ 0)
    (bound : ∀ x ∈ U, ‖(x : Ambient m)‖ ≤ (2 : ℝ)^u) :
    let H := Weak.height A u
    prob (groupOf A) σ U ≤ (Weak.tax H : ℝ) *
      eventProb ((NetTape.draw A K H).map (point A)) (Subtype.val '' U) := by
  intro H
  let μ := (NetTape.draw A K H).map (point A)
  let f : U → Ambient m := fun x => x.val.val
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (Subtype.ext e)
  have sw : Summable (fun x : U => weight σ (f x)) :=
    (show Summable (fun x : groupOf A => weight σ (x : Ambient m)) from finite_mass _ hs).subtype _
  have sm : Summable (fun x : U => (μ (f x)).toReal) :=
    (summable_mass μ).comp_injective hf
  have image : eventProb μ (Subtype.val '' U) = ∑' x : U, (μ (f x)).toReal := by
    rw [eventProb_eq_tsum, ← tsum_subtype]
    exact ((Equiv.Set.image (@Subtype.val (Ambient m) (fun x => x ∈ groupOf A)) U
      Subtype.val_injective).tsum_eq (fun y => (μ y.val).toReal)).symm
  rw [image, prob, ← tsum_div_const, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun x => gaussian_atom A K hK hA u hs x.val
    (nonzero _ x.property) (bound _ x.property)) (sw.div_const _) (sm.mul_left _)

variable {d u : ℕ} {q : ℚ}

include hK hA in
/-- Every required nonzero center has the weak sampler's hit probability.
The dyadic scale witnessing this inequality may vary with the center. -/
theorem useful (u : ℕ) (hq : 0 < q) (hd : 1 ≤ d) (hn : 132*d ≤ n)
    (hg : logRatio (groupOf A) (Real.sqrt (q : ℝ)) ≤ 17*d)
    (room : 4*n*Real.sqrt (q : ℝ) ≤ (2 : ℝ)^u)
    (z : groupOf A) (hz : z ∈ centers (groupOf A) (Real.sqrt (q : ℝ)) d)
    (hne : (z : Ambient m) ≠ 0) :
    (1/2 : ℝ) / (2 : ℝ)^(132*d) ≤ (Weak.tax (Weak.height A u) : ℝ) *
      eventProb (NetTape.draw A K (Weak.height A u)) (Weak.close A z) := by
  let s := Real.sqrt (q : ℝ)
  have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have energy : Q s (z : Ambient m) ≤ 8*d := hz
  obtain ⟨i, lo, hi⟩ := exists_scale hs energy (NetDepth.gap A z.property hne)
    (NetDepth.stopping_scale A d q hq.le)
  have hp : 0 < s / 2^i.val := by positivity
  have near := ideal (groupOf A) hp (div_le_self hs.le (one_le_pow₀ (by norm_num))) hg hd z lo hi
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv] at near
  have nz (x : groupOf A) (hx : x ∈ ball (groupOf A) z) : (x : Ambient m) ≠ 0 := by
    intro e
    change ‖(x : Ambient m) - (z : Ambient m)‖ ≤ _ at hx
    rw [e, zero_sub, norm_neg] at hx
    linarith only [hx, norm_pos_iff.mpr hne]
  have small (x : groupOf A) (hx : x ∈ ball (groupOf A) z) : ‖(x : Ambient m)‖ ≤ (2 : ℝ)^u :=
    Moves.hit_bound hs hn room energy (by rw [norm_sub_rev]; exact hx)
  refine (near.trans (gaussian_set A K hK hA u hp _ nz small)).trans ?_
  rw [eventProb_map]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply eventProb_mono
  rintro c ⟨x, hx, he⟩
  change ‖(z : Ambient m) - point A c‖ ≤ _
  rw [norm_sub_rev, ← he]
  exact hx

/-! ## Amplification and clipping -/

/-- A rejected trial contributes one entry to the raw stream as well. -/
theorem stream_length {R : ℕ} {xs : List (Spec.Coeff n)}
    (hx : xs ∈ (stream A K u R).support) : xs.length = R := by
  rw [stream, ← Routed.same_iid] at hx
  exact Poisson.iid_length _ _ _ hx

/-- Clipping preserves every position, even on histories of all failed calls. -/
theorem sample_support {k : ℕ} {xs : List (Spec.Coeff n)}
    (hx : xs ∈ (sample A K u d k).support) :
    xs.length = Moves.repetitions (Weak.height A u) d k ∧
      ∀ c ∈ xs, ‖point A c‖ ≤ (2 : ℝ)^u := by
  obtain ⟨ys, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
  exact ⟨(Moves.keep_length A u ys).trans (stream_length A K hy), Moves.keep_bound A u ys⟩

section Coverage
variable (hq : 0 < q) (hd : 1 ≤ d) (hn : 132*d ≤ n)
    (hg : logRatio (groupOf A) (Real.sqrt (q : ℝ)) ≤ 17*d)
    (room : 4*n*Real.sqrt (q : ℝ) ≤ (2 : ℝ)^u)

include hK hA hq hd hn hg room

private theorem block_hit (z : groupOf A)
    (hz : z ∈ centers (groupOf A) (Real.sqrt (q : ℝ)) d) (hne : (z : Ambient m) ≠ 0) :
    1 ≤ (Moves.blockSize (Weak.height A u) d : ℝ) *
      eventProb (NetTape.draw A K (Weak.height A u)) (Weak.close A z) := by
  have h := useful A K hK hA u hq hd hn hg room z hz hne
  rw [div_le_iff₀ (by positivity)] at h
  rw [Moves.blockSize_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  linarith only [h]

/-- Only misses at one fixed center are multiplied. A union bound on the
same stream then covers all nonzero centers. The head move covers zero. -/
theorem stream_failure (k : ℕ) :
    eventProb (stream A K u (Moves.repetitions (Weak.height A u) d k))
      {xs | NetDepth.Covered A d q xs}ᶜ ≤ 1 / (2 : ℝ)^(k+2) := by
  classical
  let H := Weak.height A u
  let μ := stream A K u (Moves.repetitions H d k)
  let s := Real.sqrt (q : ℝ)
  have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  let C := {z ∈ centers (groupOf A) s d | (z : Ambient m) ≠ 0}
  have sub : C ⊆ centers (groupOf A) s d := fun _ h => h.1
  have fin : C.Finite := (centers_finite (groupOf A) hs d).subset sub
  have size : fin.toFinset.card ≤ 2^H := by
    rw [← Set.ncard_eq_toFinset_card _ fin]
    exact (Set.ncard_le_ncard sub (centers_finite (groupOf A) hs d)).trans
      (Moves.centers_le A hA hs hn room)
  let miss (z : groupOf A) : Set (List (Spec.Coeff n)) :=
    {xs | ∀ c ∈ xs, c ∉ Weak.close A z}
  have each (z) (hz : z ∈ fin.toFinset) : eventProb μ (miss z) ≤ 1 / (2 : ℝ)^(H+(k+2)) := by
    obtain ⟨center, nz⟩ := fin.mem_toFinset.mp hz
    have hit := block_hit A K hK hA hq hd hn hg room z center nz
    rw [← Nat.add_assoc]
    exact Moves.iid_miss_le _ _ hit (H+k+2)
  refine (eventProb_mono μ ?_).trans (Moves.union_le μ _ miss size each)
  intro xs fail
  by_contra none
  apply fail
  intro v hv small
  by_cases h0 : v = 0
  · exact ⟨0, List.mem_cons_self, by simp [h0, Rect.point_zero]⟩
  by_contra absent
  exact none (Set.mem_iUnion₂.mpr ⟨⟨v, hv⟩, fin.mem_toFinset.mpr ⟨small, h0⟩,
    fun c hc near => absent ⟨c, List.mem_cons_of_mem _ hc, near⟩⟩)

/-- The deterministic cutoff preserves coverage in both directions.
In particular both spare bits of confidence survive the test. -/
theorem sample_failure (k : ℕ) :
    eventProb (sample A K u d k) {xs | NetDepth.Covered A d q xs}ᶜ ≤
      1 / (2 : ℝ)^(k+2) := by
  have same : Moves.keep A u ⁻¹' {xs | NetDepth.Covered A d q xs}ᶜ =
      {xs | NetDepth.Covered A d q xs}ᶜ :=
    Set.ext fun xs => not_congr (Moves.covered_keep_iff A hq hn room xs)
  rw [sample, eventProb_map, same]
  exact stream_failure A K hK hA hq hd hn hg room k

/-- The usual confidence bound after reserving both spare bits. -/
theorem sample_covered (k : ℕ) :
    1 - 1 / (2 : ℝ)^k ≤ eventProb (sample A K u d k) {xs | NetDepth.Covered A d q xs} := by
  have h := sample_failure A K hK hA hq hd hn hg room k
  rw [eventProb_compl] at h
  exact sub_le_comm.mp (h.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))))

/-- The full clipped experiment, with exact length on the entire support. -/
theorem net_law (k : ℕ) :
    let H := Weak.height A u
    let R := Moves.repetitions H d k
    let μ := (iidList (NetTape.draw A K H) R).map (Moves.keep A u)
    (∀ xs ∈ μ.support, xs.length = R ∧ ∀ c ∈ xs, ‖point A c‖ ≤ (2 : ℝ)^u) ∧
    1 - (2 : ℝ)^(-(k : ℝ)) ≤ eventProb μ {xs | NetDepth.Covered A d q xs} := by
  intro H R μ
  have law : μ = sample A K u d k := by rw [sample, stream]
  rw [law]
  refine ⟨fun _ hx => sample_support A K hx, ?_⟩
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div]
  exact sample_covered A K hK hA hq hd hn hg room k

end Coverage

/-! ## One shared stream -/

variable {a b R T : ℕ}

/-- The raw prefix has the exact marginal for any service, also when
the prefix is empty or the whole stream. -/
theorem stream_take (u : ℕ) (h : R ≤ T) :
    (stream A K u T).map (List.take R) = stream A K u R := by
  rw [stream, stream, ← Routed.same_iid, ← Routed.same_iid]
  exact Poisson.iid_take _ h

/-- Clipping only the raw prefix implements the smaller experiment. -/
theorem takeMoves_law {k : ℕ} (h : Moves.repetitions (Weak.height A u) d k ≤ T) :
    (stream A K u T).map (Moves.takeMoves A u (Moves.repetitions (Weak.height A u) d k)) =
      sample A K u d k := by
  rw [sample, ← stream_take A K u h, PMF.map_comp]
  rfl

/-- Clipping first and taking a prefix gives the very same law. -/
theorem sample_take (u k : ℕ) (hab : a ≤ b) :
    (sample A K u b k).map (List.take (Moves.repetitions (Weak.height A u) a k)) =
      sample A K u a k := by
  rw [sample, Moves.map_keep_take]
  exact takeMoves_law A K (Moves.repetitions_mono _ k hab)

/-- Length and radius hold for every supported prefix, even on a net miss. -/
theorem prefix_support {k : ℕ} (hab : a ≤ b) {xs : List (Spec.Coeff n)}
    (hx : xs ∈ (sample A K u b k).support) :
    let ys := xs.take (Moves.repetitions (Weak.height A u) a k)
    ys.length = Moves.repetitions (Weak.height A u) a k ∧
      ∀ c ∈ ys, ‖point A c‖ ≤ (2 : ℝ)^u := by
  apply sample_support A K
  rw [← sample_take A K u k hab, PMF.mem_support_map_iff]
  exact ⟨xs, hx, rfl⟩

section Pair
variable {x y : ℚ} (hx : 0 < x) (hy : 0 < y) (ha : 1 ≤ a) (hab : a ≤ b) (hn : 132*b ≤ n)
    (gx : logRatio (groupOf A) (Real.sqrt (x : ℝ)) ≤ 17*a)
    (gy : logRatio (groupOf A) (Real.sqrt (y : ℝ)) ≤ 17*b)
    (rx : 4*n*Real.sqrt (x : ℝ) ≤ (2 : ℝ)^u)
    (ry : 4*n*Real.sqrt (y : ℝ) ≤ (2 : ℝ)^u)

include hK hA hx hy ha hab hn gx gy rx ry

/-- The two failures on the same table cost at most one of the spare bits.
No conditional independence of the two coverage events is used. -/
theorem shared_failure (k : ℕ) :
    eventProb (sample A K u b k)
      {xs | NetDepth.Covered A a x (xs.take (Moves.repetitions (Weak.height A u) a k)) ∧
        NetDepth.Covered A b y xs}ᶜ ≤ 1 / (2 : ℝ)^(k+1) := by
  let short := List.take (α := Spec.Coeff n) (Moves.repetitions (Weak.height A u) a k)
  let E := short ⁻¹' {xs | NetDepth.Covered A a x xs}
  let F := {xs | NetDepth.Covered A b y xs}
  let μ := sample A K u b k
  have first : eventProb μ Eᶜ ≤ 1 / (2 : ℝ)^(k+2) := by
    have fail := sample_failure A K hK hA hx ha (by omega) gx rx k
    rw [← sample_take A K u k hab, eventProb_map] at fail
    exact fail
  have second := sample_failure A K hK hA hy (ha.trans hab) hn gy ry k
  change eventProb μ (E ∩ F)ᶜ ≤ _
  rw [Set.compl_inter]
  exact ((eventProb_union_le μ Eᶜ Fᶜ).trans (add_le_add first second)).trans_eq (two_failures k)

/-- A single clipped long table suffices for both budgets at confidence k. -/
theorem shared_prefixes (k : ℕ) :
    1 - 1 / (2 : ℝ)^k ≤ eventProb (sample A K u b k)
      {xs | NetDepth.Covered A a x (xs.take (Moves.repetitions (Weak.height A u) a k)) ∧
        NetDepth.Covered A b y xs} := by
  have h := shared_failure A K hK hA hx hy ha hab hn gx gy rx ry k
  rw [eventProb_compl] at h
  exact sub_le_comm.mp (h.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))))

/-- Each client can clip just its own raw prefix. Even if more entries
are supplied, the two clients together lose at most one confidence bit. -/
theorem shared_stream (k : ℕ) (hT : Moves.repetitions (Weak.height A u) b k ≤ T) :
    let H := Weak.height A u
    1 - 1 / (2 : ℝ)^(k+1) ≤ eventProb (stream A K u T)
      {xs | NetDepth.Covered A a x (Moves.takeMoves A u (Moves.repetitions H a k) xs) ∧
        NetDepth.Covered A b y (Moves.takeMoves A u (Moves.repetitions H b k) xs)} := by
  intro H
  have h := shared_failure A K hK hA hx hy ha hab hn gx gy rx ry k
  rw [eventProb_compl, ← takeMoves_law A K hT, eventProb_map] at h
  apply (sub_le_comm.mp h).trans
  apply eventProb_mono
  rintro xs ⟨first, second⟩
  rw [Moves.take_takeMoves A u (Moves.repetitions_mono H k hab)] at first
  exact ⟨first, second⟩

end Pair

section Grid
open CVP.Parameters

/-- Even on a failed history, the cold table is a proper prefix and the
entire preprocessing budget is exactly the hot count. -/
theorem cold_hot_lengths {c : Schedule} (large : Large c n) {k : ℕ}
    {xs : List (Spec.Coeff n)} (hx : xs ∈ (sample A K u (hot c n) k).support) :
    let H := Weak.height A u
    let R := Moves.repetitions H (cold c n) k
    (xs.take R).length = R ∧ R < xs.length ∧
      xs.length = Moves.repetitions H (hot c n) k ∧ ∀ v ∈ xs, ‖point A v‖ ≤ (2 : ℝ)^u := by
  intro H R
  have sep := large.grid.1
  have lt : cold c n < hot c n := by omega
  have long := sample_support A K hx
  have short := prefix_support A K lt.le hx
  exact ⟨short.1, (Moves.repetitions_strict H k lt).trans_eq long.1.symm, long⟩

include hK hA in
/-- Two strictly ordered positions on the actual rational grid, served by
one clipped hot stream. The grid exponent is fixed before the positions
are selected. A fitting schedule above its cutoff supplies `large`. -/
theorem cold_hot_grid {c : Schedule} (large : Large c n) (k : ℕ) :
    let G := Grid.squares (Grid.matrixGrid A)
    let U := Moves.gridExponent A
    let H := Weak.height A U
    ∃ (i j : Fin G.length) (x y : ℚ), i < j ∧
      x = (G[i].1 : ℚ) / G[i].2 ∧ y = (G[j].1 : ℚ) / G[j].2 ∧ 0 < x ∧ x < y ∧
      Grid.Admissible (groupOf A) (cold c n) (Real.sqrt (x : ℝ)) ∧
      Grid.Admissible (groupOf A) (hot c n) (Real.sqrt (y : ℝ)) ∧
      1 - 1 / (2 : ℝ)^k ≤ eventProb (sample A K U (hot c n) k)
        {xs | NetDepth.Covered A (cold c n) x (xs.take (Moves.repetitions H (cold c n) k)) ∧
          NetDepth.Covered A (hot c n) y xs} := by
  intro G U H
  obtain ⟨sep, fit⟩ := large.grid
  have hab : cold c n ≤ hot c n := by omega
  have hn : 132 * hot c n ≤ n := by have := large.width; omega
  obtain ⟨i, j, x, y, ij, ex, ey, hx, xy, gx, gy⟩ :=
    (Grid.matrix_grid_ordered A hA large.cold_pos hab fit).squared
  have strict : logRatio (groupOf A) (Real.sqrt (x : ℝ)) <
      logRatio (groupOf A) (Real.sqrt (y : ℝ)) :=
    gx.2.2.trans_lt ((show 17*(cold c n : ℝ) < 16*(hot c n : ℝ) by
      exact_mod_cast sep).trans_le gy.2.1)
  have lt : x < y := xy.lt_of_ne fun e => strict.ne (by rw [e])
  have idx : i < j := ij.lt_of_ne fun e => lt.ne (ex.trans (by rw [e, ey]))
  have room (a : Fin G.length) :
      4*n*Real.sqrt (((G[a].1 : ℚ) / G[a].2 : ℚ) : ℝ) ≤ (2 : ℝ)^U :=
    Moves.grid_room A (List.getElem_mem a.isLt)
  refine ⟨i, j, x, y, idx, ex, ey, hx, lt, gx, gy, ?_⟩
  exact shared_prefixes A K hK hA hx (hx.trans lt) large.cold_pos hab hn gx.2.2 gy.2.2
    (by rw [ex]; exact room i) (by rw [ey]; exact room j) k

end Grid

end Net

/-! ## Lists in a shared environment -/

open CVP.IntegerAveraging CVP.ParityMass

variable {p n d a m k w R B u J r : ℕ} (A : Spec.Basis p n) (t : Fin p → ℚ) (q δ : ℚ)
    {Θ : Type} (env : PMF Θ) (moves : Θ → List (Vec n))
    (order : Fin n ≃ Fin (15*d) ⊕ Fin m) (sampler : Θ → Front.Sampler d m n B)

/-- Keep the history alongside the output of the original builder. The only
fresh randomness after fixing the history is the prescribed tree tape. -/
noncomputable def jointBuild (k a w R : ℕ) : PMF (Θ × List (Vec n)) :=
  env.bind fun θ => (Poisson.uniform (Front.Bits (Front.totalBits d m n k w B R))).map
    fun bits => (θ, Lists.finish A t q δ d a (moves θ)
      (Front.matrixRoots order k a w R (sampler θ) bits))

/-- Recording the list preserves the full law of the setup. -/
theorem jointBuild_fst (k a w R : ℕ) :
    (jointBuild A t q δ env moves order sampler k a w R).map Prod.fst = env := by
  rw [jointBuild, PMF.map_bind]
  simp only [PMF.map_comp]
  conv_rhs => rw [← PMF.bind_pure env]
  apply congrArg (PMF.bind env)
  exact funext fun θ => PMF.map_const _ θ

/-- Forgetting the history gives exactly the original list builder. -/
theorem jointBuild_snd (k a w R : ℕ) :
    (jointBuild A t q δ env moves order sampler k a w R).map Prod.snd =
      Lists.build A t q δ env moves order sampler k a w R := by
  simp only [jointBuild, Lists.build, PMF.map_bind, PMF.map_comp]
  rfl

variable (K : NetTape.Service p n)
    (hK : ∀ Q : Spec.Basis p n, 0 < n → LinearIndependent ℚ Q.col →
      (2 : ℝ) / 3 ≤ eventProb (K Q) {c | Spec.Shortest Q c})
    (hA : LinearIndependent ℚ A.col) (hq : 0 < q) (hδ : 0 ≤ δ)
    (tol : (Real.pi / Real.log 2) * (δ : ℝ) ≤ d*(q : ℝ))
    (reps : 32*(min n (a+18*d)+u) ≤ R)
    (hk : 3 ≤ k) (hw : (2*(k+1)+1)*(k+1)+4 ≤ w) (hd : 8*(k+1+1) ≤ d)
    (hn : 132*d ≤ n)
    (width : Grid.Admissible (groupOf A) d (Real.sqrt (q : ℝ)))
    (mass : ratio (groupOf A) (origin t) (Real.sqrt (q : ℝ)) ≤ (2 : ℝ)^a)
    (room : 4*n*Real.sqrt (q : ℝ) ≤ (2 : ℝ)^r)
    (law : env.map moves = sample A K r d J)
    (bad : Set Θ)
    (prec : ∀ θ ∈ env.support, θ ∉ bad →
      Front.Precise (Front.layout hA order) (Front.coordinates hA) (Front.target t)
        (sampler θ) width.1 k w)

include law in
/-- Both length guarantees hold together on every supported outcome.
Neither the service success premise nor leaf precision is required. -/
theorem joint_support {z : Θ × List (Vec n)}
    (hz : z ∈ (jointBuild A t q δ env moves order sampler k a w R).support) :
    (moves z.1).length = Moves.repetitions (Weak.height A r) d J ∧
      (∀ v ∈ moves z.1, ‖point A v‖ ≤ (2 : ℝ)^r) ∧ z.2.length ≤ Lists.budget a d := by
  have hθ : z.1 ∈ env.support := by
    rw [← jointBuild_fst A t q δ env moves order sampler k a w R, PMF.mem_support_map_iff]
    exact ⟨z, hz, rfl⟩
  have hm : moves z.1 ∈ (sample A K r d J).support := by
    rw [← law, PMF.mem_support_map_iff]
    exact ⟨z.1, hθ, rfl⟩
  obtain ⟨len, bound⟩ := sample_support A K hm
  refine ⟨len, bound, Lists.build_length (k := k) (w := w) (R := R)
    A t q δ env moves order sampler ?_⟩
  rw [← jointBuild_snd, PMF.mem_support_map_iff]
  exact ⟨z, hz, rfl⟩

include hK hA hq hδ tol reps hk hw hd hn width mass room law prec in
/-- The very same history has a good setup, a covering net and a good
output list. Charging the union of bad histories just once retains the
single-net error term even for this joint event. -/
theorem joint_from_service :
    1 - (eventProb env bad + 1/(2 : ℝ)^(J+2) + Real.exp (-(u : ℝ))) ≤
      eventProb (jointBuild A t q δ env moves order sampler k a w R)
        {z | z.1 ∉ bad ∧ NetDepth.Covered A d q (moves z.1) ∧ Lists.Good A t δ d a z.2} := by
  let miss := moves ⁻¹' {xs | NetDepth.Covered A d q xs}ᶜ
  have net : eventProb env miss ≤ 1 / (2 : ℝ)^(J+2) := by
    rw [← eventProb_map, law]
    exact sample_failure A K hK hA hq (by omega) hn width.2.2 room J
  have history := (eventProb_union_le env bad miss).trans (add_le_add_right net _)
  apply sub_le_comm.mp
  rw [← eventProb_compl, jointBuild]
  refine (Lists.charge_bad env _ (bad ∪ miss) _ (Real.exp_pos _).le ?_).trans
    (add_le_add_left history _)
  intro θ hθ good
  have hb : θ ∉ bad := fun h => good (Or.inl h)
  have covered : NetDepth.Covered A d q (moves θ) := by
    by_contra h
    exact good (Or.inr h)
  rw [eventProb_compl, eventProb_map]
  apply sub_le_comm.mp
  have hit := Front.matrix_call hA order (sampler θ) hq hδ tol reps hk hw hd width mass
    (prec θ hθ hb)
  refine hit.trans (eventProb_mono _ ?_)
  exact fun _ h => ⟨hb, covered, Lists.finish_good A t q δ hA hq hδ tol width mass covered
    h.2.1 h.2.2⟩

include hK hA hq hδ tol reps hk hw hd width mass room prec in
/-- A list call on the short prefix while the entire long table is available
to the leaf setup. Both nets and the list are good on the same outcome. -/
theorem joint_from_prefix {D : ℕ} {y : ℚ} (hdD : d ≤ D) (hnD : 132*D ≤ n)
    (hy : 0 < y) (gy : logRatio (groupOf A) (Real.sqrt (y : ℝ)) ≤ 17*D)
    (ry : 4*n*Real.sqrt (y : ℝ) ≤ (2 : ℝ)^r)
    (long : env.map moves = sample A K r D J) :
    let short := List.take (Moves.repetitions (Weak.height A r) d J) ∘ moves
    1 - (eventProb env bad + 1/(2 : ℝ)^(J+1) + Real.exp (-(u : ℝ))) ≤
      eventProb (jointBuild A t q δ env short order sampler k a w R)
        {z | z.1 ∉ bad ∧ NetDepth.Covered A D y (moves z.1) ∧
          NetDepth.Covered A d q (short z.1) ∧ Lists.Good A t δ d a z.2} := by
  intro short
  have marginal : env.map short = sample A K r d J := by
    rw [← PMF.map_comp, long, sample_take A K r J hdD]
  let miss := moves ⁻¹' {xs | NetDepth.Covered A D y xs}ᶜ
  have hot : eventProb env miss ≤ 1 / (2 : ℝ)^(J+2) := by
    rw [← eventProb_map, long]
    exact sample_failure A K hK hA hy (by omega) hnD gy ry J
  have setup := (eventProb_union_le env bad miss).trans (add_le_add_right hot _)
  have both := joint_from_service A t q δ env short order sampler K hK hA hq hδ tol reps
    hk hw hd (by omega) width mass room marginal (bad ∪ miss)
    (fun θ hθ ok => prec θ hθ (fun h => ok (Or.inl h)))
  refine le_trans ?_ (both.trans (eventProb_mono _ ?_))
  · linarith only [setup, two_failures J]
  · rintro z ⟨ok, cold, good⟩
    refine ⟨fun h => ok (Or.inl h), ?_, cold, good⟩
    by_contra h
    exact ok (Or.inr h)

include hK hA hq hδ tol reps hk hw hd hn width mass room law prec in
/-- The original list builder with an arbitrary service. Only the movement
marginal is fixed. The leaf sampler can depend on the whole history,
including every move. The length cap applies even on unsuccessful runs. -/
theorem build_from_service :
    let μ := Lists.build A t q δ env moves order sampler k a w R
    (∀ ys ∈ μ.support, ys.length ≤ Lists.budget a d) ∧
    1 - (eventProb env bad + 1/(2 : ℝ)^(J+2) + Real.exp (-(u : ℝ))) ≤
      eventProb μ {ys | Lists.Good A t δ d a ys} := by
  intro μ
  refine ⟨fun _ h => Lists.build_length A t q δ env moves order sampler h, ?_⟩
  have fail := Lists.build_failure A t q δ env moves order sampler hA hq hδ tol reps hk hw hd
    width mass bad prec
  rw [law, eventProb_compl] at fail
  have net := sample_failure A K hK hA hq (by omega : 1 ≤ d) hn width.2.2 room J
  exact sub_le_comm.mp (fail.trans (add_le_add_left (add_le_add_right net _) _))

end CVPRelease.RobustNet
