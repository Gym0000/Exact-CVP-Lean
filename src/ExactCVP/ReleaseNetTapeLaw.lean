import ExactCVP.ReleaseNetTapeProgram

/-!
# Exact finite-tape law

The reply distribution is an arbitrary kernel on the transmitted matrix.
It can have infinite support. Preselecting the independent multiplier is
justified by commuting PMF binds after fixing the entire residue vector.
-/

noncomputable section
namespace CVPRelease.NetTape

open Draw GDD.External

variable {m n H p j : ℕ}

/-- The decoded bin pair and the three complete later blocks are independent. -/
theorem unpack_bind {α : Type*} (n H : ℕ)
    (f : Bin H → Bin H → Bits (H + 16) → Bits (Residue.budget n H 1) → Bits (H + 1) → PMF α) :
    ((uniform (Tape n H)).bind fun x =>
      let b := unpack n H x
      f b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2) =
    (((Mixture.exactDraws n).word (binBits H)).bind fun u =>
      ((Mixture.exactDraws n).word (binBits H)).bind fun v =>
        (uniform (Bits (H + 16))).bind fun t =>
          (uniform (Bits (Residue.budget n H 1))).bind fun r =>
            (uniform (Bits (H + 1))).bind (f u v t r)) := by
  let : NeZero (Range.binCount H) := ⟨Nat.ne_of_gt (Nat.two_pow_pos (binBits H))⟩
  let g (b : Blocks n H) := f b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2
  have h : (uniform (Tape n H)).map (unpack n H) = uniform (Blocks n H) :=
    uniform_map_equiv (Equiv.ofBijective _ (unpack_bijective n H))
  change (uniform (Tape n H)).bind (g ∘ unpack n H) = _
  rw [← PMF.bind_map, h]
  unfold Blocks
  simp only [uniform_prod, PMF.bind_bind, PMF.bind_map, PMF.map_bind]
  rfl

/-- A single external kernel, indexed only by the actual rational request. -/
abbrev Service (m n : ℕ) := Spec.Basis m n → PMF (Spec.Coeff n)

variable (A : Spec.Basis m n) (K : Service m n)

/-- Keep the padding atom distinct until the final fallback. -/
def serve : Plan m n → PMF (Option (Spec.Coeff n))
  | .padding => PMF.pure none
  | .rejected => PMF.pure (some 0)
  | .ask c => (K c.query).map fun v => some (c.decode v)

/-- Use the pure query projection and completion with a single optional reply. -/
def answer (plan : Plan m n) : PMF (Spec.Coeff n) :=
  plan.run PMF.pure PMF.map K

theorem serve_orZero (plan : Plan m n) :
    (serve K plan).map Mixture.orZero = answer K plan := by
  cases plan <;> simp only [serve, answer, Plan.run, Plan.query?, PMF.pure_map, PMF.map_comp] <;> rfl

/-- One unconditional equality for acceptance, rank zero and pivot rejection. -/
theorem request_law [NeZero p] (z : GFH.Residues n p) (a : ℤ) :
    serve K (request A z a) =
      (Rect.serviceKernel A (Mixture.exactDraws n) K p z).map
        (fun c => some (Forced.scale a c)) := by
  unfold request
  cases h : Rect.prepare A z with
  | none =>
    rw [Rect.serviceKernel_rejected A _ K h]
    change PMF.pure (some (0 : Spec.Coeff n)) =
      (PMF.pure (0 : Spec.Coeff n)).map (fun c => some (Forced.scale a c))
    rw [PMF.pure_map, Forced.scale_eq, smul_zero]
  | some pair =>
    obtain ⟨D, Q⟩ := pair
    rw [Rect.serviceKernel_accepted A _ K h]
    change _ = ((K Q).map (Forced.computeDecode D)).map _
    rw [PMF.map_comp]
    rfl

/-- Conditional on a fixed residue the signed word can be drawn before
the reply. No correctness or finite support of the service is assumed. -/
theorem signed_law [NeZero p] (z : GFH.Residues n p) (hj : j ≤ H) :
    ((uniform (Bits (H + 1))).bind fun s =>
      serve K (request A z (Range.signedCandidate j (signed j s)))) =
    ((Rect.serviceKernel A (Mixture.exactDraws n) K p z).bind fun c =>
      ((Mixture.exactDraws n).signedWord j).map
        (fun w => Forced.scale (Range.signedCandidate j w) c)).map some := by
  let f (w : Bool × Fin (Nat.pow 2 j)) := serve K (request A z (Range.signedCandidate j w))
  change (uniform (Bits (H + 1))).bind (f ∘ signed j) = _
  rw [← PMF.bind_map, signed_uniform hj, PMF.map_bind]
  unfold f
  simp only [request_law, PMF.map_comp]
  exact PMF.bind_comm _ _ (fun w c => PMF.pure (some (Forced.scale (Range.signedCandidate j w) c)))

/-- This identity uses the full padded block, including the rejection region.
It holds for every positive modulus, independently of its size. -/
theorem forModulus_law (p : ℕ) [NeZero p] (hj : j ≤ H) :
    ((uniform (Bits (Residue.budget n H 1))).bind fun r =>
      (uniform (Bits (H + 1))).bind fun s => serve K (forModulus A H j p r s)) =
    (Mixture.branch (Residue.paddedDraws n H 1)
      (Rect.serviceKernel A (Mixture.exactDraws n) K) j p).map some := by
  let F := fun z : GFH.Residues n p =>
    (Rect.serviceKernel A (Mixture.exactDraws n) K p z).bind fun c =>
      ((Mixture.exactDraws n).signedWord j).map
        (fun w => Forced.scale (Range.signedCandidate j w) c)
  change _ = (((uniform (Bits (Residue.budget n H 1))).map
    (Residue.paddedDraw n p H 1)).bind F).map some
  rw [PMF.bind_map, PMF.map_bind]
  exact congrArg (PMF.bind _) (funext fun r =>
    signed_law A K (Residue.paddedDraw n p H 1 r) hj)

/-- At either invalid bin all later bits are ignored. At valid bins only
the selected prefix of the modulus block is used. -/
theorem atBins_law (H : ℕ) (u v : Bin H) :
    ((uniform (Bits (H + 16))).bind fun t =>
      (uniform (Bits (Residue.budget n H 1))).bind fun r =>
        (uniform (Bits (H + 1))).bind fun s => serve K (atBins A H u v t r s)) =
    Mixture.atBins (Residue.paddedDraws n H 1)
      (Rect.serviceKernel A (Mixture.exactDraws n) K) H u v := by
  unfold atBins Mixture.atBins
  by_cases h : u.val ≤ H ∧ v.val ≤ H
  · simp only [ite_eq_left h]
    let i := u.val + 16
    let f := fun t : Fin (Nat.pow 2 i) =>
      (uniform (Bits (Residue.budget n H 1))).bind fun r =>
        (uniform (Bits (H + 1))).bind fun s =>
          serve K (forModulus A H v.val (Range.candidate i t) r s)
    let d := Residue.paddedDraws n H 1
    let R := Rect.serviceKernel A (Mixture.exactDraws n) K
    change (uniform (Bits (H + 16))).bind (f ∘ offset i) = (Mixture.inRange d R i v.val).map some
    have hi : i ≤ H + 16 := Nat.add_le_add_right h.1 16
    rw [← PMF.bind_map, offset_uniform hi]
    let g := fun t : Fin (Nat.pow 2 i) =>
      let : NeZero (Range.candidate i t) := ⟨(Mixture.candidate_pos i t).ne'⟩
      Mixture.branch d R v.val (Range.candidate i t)
    change _ = (((Mixture.exactDraws n).word i).bind g).map some
    rw [PMF.map_bind]
    apply congrArg (PMF.bind ((Mixture.exactDraws n).word i))
    funext t
    let : NeZero (Range.candidate i t) := ⟨(Mixture.candidate_pos i t).ne'⟩
    exact forModulus_law A K _ h.2
  · simp only [ite_eq_right h, PMF.bind_const]
    rfl

/-- Keep `none` for padding and `some 0` for local rejection. -/
theorem tape_law (H : ℕ) :
    ((uniform (Tape n H)).map (prepare A H)).bind (serve K) =
      Mixture.run (Residue.paddedDraws n H 1)
        (Rect.serviceKernel A (Mixture.exactDraws n) K) H := by
  rw [PMF.bind_map]
  have e := unpack_bind n H (fun u v t r s => serve K (atBins A H u v t r s))
  refine e.trans ?_
  apply congrArg (PMF.bind ((Mixture.exactDraws n).word (binBits H)))
  funext u
  apply congrArg (PMF.bind ((Mixture.exactDraws n).word (binBits H)))
  exact funext fun v => atBins_law A K H u v

/-- The coefficient law of the pure host and one external reply kernel. -/
def draw (H : ℕ) : PMF (Spec.Coeff n) :=
  ((uniform (Tape n H)).map (prepare A H)).bind (answer K)

theorem draw_law (H : ℕ) :
    draw A K H =
      (Mixture.run (Residue.paddedDraws n H 1)
        (Rect.serviceKernel A (Mixture.exactDraws n) K) H).map Mixture.orZero := by
  rw [← tape_law, PMF.map_bind]
  simp only [serve_orZero]
  rfl

end CVPRelease.NetTape
