import ExactCVP.ReleaseNetBoundsClip

/-!
# From a single capped call to the whole movement table

All support statements refer to the actual service. The optional stronger
post-clipping estimate uses only column independence and the ball test.
The aggregate bound keeps the repetition factor separate from word size.
-/

namespace CVPRelease.NetBounds

open Spec CVP.FixedMoves CVP.Parameters GDD.Prob
open LinftySVP.Algorithm (Program)

variable {m n L H h w d k u U R : ℕ} {A : Basis m n}
  {S : Program} {T : Cost} {K : NetTape.Service m n}
  {bits : NetTape.Tape n h} {v : Coeff n} {xs : List (Coeff n)}

/-- Recover the actual saved operands and the supported reply on every
issued branch, even when the final result is zero. -/
theorem answer_cases
    (hv : v ∈ (NetTape.answer K (NetTape.prepare A h bits)).support) :
    ((NetTape.prepare A h bits).query? = none ∧ v = 0) ∨
    ∃ c z, NetTape.prepare A h bits = .ask c ∧ z ∈ (K c.query).support ∧ c.decode z = v := by
  cases hp : NetTape.prepare A h bits with
  | padding | rejected =>
    rw [NetTape.answer_no_query K (by rw [hp]; rfl), PMF.mem_support_pure_iff] at hv
    exact Or.inl ⟨rfl, hv⟩
  | ask c =>
    rw [hp] at hv
    change v ∈ ((K c.query).map c.decode).support at hv
    obtain ⟨z, hz, he⟩ := (PMF.mem_support_map_iff ..).mp hv
    exact Or.inr ⟨c, z, rfl, hz, he⟩

theorem answer_words (hl : (svpBits A).length ≤ L) (hh : h ≤ H)
    (hv : v ∈ (NetTape.answer (NetCall.service S T) (NetTape.prepare A h bits)).support) :
    Words v (outputBits L H) := by
  rcases answer_cases hv with ⟨_, rfl⟩ | ⟨c, z, req, hz, rfl⟩
  · exact Words.zero _ _
  · exact (service_decode (prepare_le req hl hh) hz).output

theorem draw_words (hl : (svpBits A).length ≤ L) (hh : h ≤ H)
    (hv : v ∈ (NetTape.draw A (NetCall.service S T) h).support) :
    Words v (outputBits L H) := by
  obtain ⟨plan, hp, hv⟩ := (PMF.mem_support_bind_iff ..).mp hv
  obtain ⟨bits, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hp
  exact answer_words hl hh hv

theorem draw_point (hv : v ∈ (NetTape.draw A (NetCall.service S T) h).support) :
    PointBounds A v (svpBits A).length (outputBits (svpBits A).length h) :=
  point_bounds le_rfl (draw_words le_rfl le_rfl hv)

/-- Extract any occurrence in a supported list, without a distinctness
condition and also when the list generator admits infinite support. -/
theorem iid_member {α : Type*} {μ : PMF α} {ys : List α}
    (hy : ys ∈ (iidList μ R).support) : ∀ y ∈ ys, y ∈ μ.support := by
  induction R generalizing ys with
  | zero =>
    rw [iidList_zero, PMF.mem_support_pure_iff] at hy
    simp [hy]
  | succ r ih =>
    rw [iidList_succ] at hy
    obtain ⟨x, hx, htail⟩ := (PMF.mem_support_bind_iff ..).mp hy
    obtain ⟨zs, hzs, rfl⟩ := (PMF.mem_support_map_iff ..).mp htail
    intro y mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact hx
    · exact ih hzs y h

theorem stream_member (hx : xs ∈ (RobustNet.stream A K u R).support) (hv : v ∈ xs) :
    v ∈ (NetTape.draw A K (Weak.height A u)).support :=
  iid_member hx _ hv

theorem stream_clip (hl : (svpBits A).length ≤ L) (hh : Weak.height A u ≤ H) (hu : u ≤ U)
    (hx : xs ∈ (RobustNet.stream A (NetCall.service S T) u R).support) (hv : v ∈ xs) :
    ClipBounds A v u L (outputBits L H) U :=
  clip_bounds hl (draw_words hl hh (stream_member hx hv)) hu

/-- The extra deterministic zero used by the correction algorithm also fits. -/
theorem keep_words (A : Basis m n) (u : ℕ) (hx : ∀ x ∈ xs, Words x w)
    (hv : v ∈ 0 :: Moves.keep A u xs) : Words v w := by
  rcases List.mem_cons.mp (Moves.keep_subset A u xs hv) with rfl | h
  · exact Words.zero _ _
  · exact hx _ h

/-- For independent columns the post-clipping bound improves, even if
the original list came from a completely unrestricted source. -/
theorem keep_short (ha : LinearIndependent ℚ A.col) (hv : v ∈ Moves.keep A u xs) :
    Words v ((svpBits A).length / 2 + u) :=
  ShortBits.point_size_le A ha (Moves.keep_bound A u xs v hv)

theorem sample_short (ha : LinearIndependent ℚ A.col)
    (hx : xs ∈ (RobustNet.sample A K u d k).support) (hv : v ∈ xs) :
    PointBounds A v (svpBits A).length ((svpBits A).length / 2 + u) := by
  obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
  exact point_bounds le_rfl (keep_short ha hv)

/-- A wire estimate for the concatenation of complete answers. -/
theorem table_wire (hx : ∀ x ∈ xs, Words x w) :
    (xs.flatMap answer).length ≤ xs.length * (n * (2*w + 2) + 1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun y hy => hx y (List.mem_cons_of_mem _ hy))
      (hx x List.mem_cons_self).wire

/-- Only the number of positions carries the exponential dependence on d. -/
def countBound (H d k : ℕ) : ℕ :=
  75497472 * (H+17) * Nat.pow (H+1) 2 * (H+k+2) * Nat.pow 2 (132*d)

theorem countBound_eq (H d k : ℕ) :
    countBound H d k = 75497472 * (H+17) * (H+1)^2 * (H+k+2) * 2^(132*d) := rfl

theorem repetitions_le (hh : h ≤ H) : Moves.repetitions h d k ≤ countBound H d k := by
  apply (WeakStable.count h d k).trans
  rw [countBound_eq]
  gcongr

/-- The raw list, its clipping arithmetic and the retained positions belong
to one and the same sample. The wire includes a marker per vector. -/
structure SampleBounds (A : Basis m n) (S : Program) (T : Cost)
    (u d k L H U : ℕ) (xs : List (Coeff n)) : Prop where
  length : xs.length = Moves.repetitions (Weak.height A u) d k
  count : xs.length ≤ countBound H d k
  raw : ∃ ys, ys ∈ (RobustNet.stream A (NetCall.service S T) u
      (Moves.repetitions (Weak.height A u) d k)).support ∧ Moves.keep A u ys = xs ∧
      ∀ y ∈ ys, ClipBounds A y u L (outputBits L H) U
  kept : ∀ v ∈ 0 :: xs, PointBounds A v L (outputBits L H)
  norm : ∀ v ∈ xs, ‖point A v‖ ≤ (2 : ℝ)^u
  wire : (xs.flatMap answer).length ≤ countBound H d k * (n * (2 * outputBits L H + 2) + 1)

theorem sample_le (hl : (svpBits A).length ≤ L) (hh : Weak.height A u ≤ H) (hu : u ≤ U)
    (hx : xs ∈ (RobustNet.sample A (NetCall.service S T) u d k).support) :
    SampleBounds A S T u d k L H U xs := by
  have hs := RobustNet.sample_support A _ hx
  have hc := hs.1.le.trans (repetitions_le hh)
  obtain ⟨ys, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
  have raw (y : Coeff n) (h : y ∈ ys) := stream_clip hl hh hu hy h
  have kept (x : Coeff n) (h : x ∈ 0 :: Moves.keep A u ys) :=
    keep_words A u (fun y hy => (raw y hy).input.words) h
  exact ⟨hs.1, hc, ⟨ys, hy, rfl, raw⟩, fun x h => point_bounds hl (kept x h), hs.2,
    (table_wire (fun x h => kept x (List.mem_cons_of_mem _ h))).trans
      (Nat.mul_le_mul_right _ hc)⟩

theorem sample (hx : xs ∈ (RobustNet.sample A (NetCall.service S T) u d k).support) :
    SampleBounds A S T u d k (svpBits A).length (Weak.height A u) u xs :=
  sample_le le_rfl le_rfl le_rfl hx

/-- The executable driver instantiated with its actual fair-tape action. -/
theorem program (hx : xs ∈ (RobustNet.program A u d k
    (Draw.fairBits (NetTape.length n (Moves.height A u))) (NetCall.service S T)).support) :
    SampleBounds A S T u d k (svpBits A).length (Moves.height A u) u xs := by
  rw [RobustNet.program_law] at hx
  rw [Moves.height_eq]
  exact sample hx

end CVPRelease.NetBounds
