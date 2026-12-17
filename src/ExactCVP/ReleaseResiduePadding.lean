import ExactCVP.ReleaseResidueMixture

/-! # One residue tape length for all moduli in a trial

For a fixed exponent bound the program can reserve the same finite number
of bits before seeing the candidate modulus. The requested prefix has
exactly the unpadded law, even for a zero-length prefix or suffix.
-/

namespace CVPRelease.Residue

open GDD.External GDD.External.SD16 GDD.Prob

/-- Read the first `k` bits. Extension by false makes the function total on
shorter inputs, which the valid-bin bound rules out in the trial. -/
def prefixBits {b : ℕ} (k : ℕ) (bits : Fin b → Bool) : Fin k → Bool :=
  fun i => if h : i.val < b then bits ⟨i.val, h⟩ else false

/-- Reserve this many fair bits independently of the modulus word. -/
def budget (n H r : ℕ) : ℕ := r * (n * (H + 17))

/-- Ignore the suffix after the final complete attempt. -/
def paddedDraw (n p H r : ℕ) (bits : Fin (budget n H r) → Bool) : GFH.Residues n p :=
  draw n p r (prefixBits (bitCount n p r) bits)

variable {k b n p H r : ℕ}

theorem prefixBits_eq (hk : k ≤ b) (bits : Fin b → Bool) :
    prefixBits k bits = fun i => bits (Fin.castLE hk i) := by
  funext i
  rw [prefixBits, dite_eq_left (i.isLt.trans_le hk)]
  rfl

/-- The mean of an observable that ignores the second component. -/
theorem mean_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (f : α → ℝ) :
    Weights.mean (fun x : α × β => f x.1) = Weights.mean f := by
  have hb : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [Weights.mean, Weights.mean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [mul_comm (Fintype.card α : ℝ), mul_div_mul_left _ _ hb]

/-- Uniform full strings induce the uniform law on any available prefix. -/
theorem mean_prefixBits (hk : k ≤ b) (f : (Fin k → Bool) → ℝ) :
    Weights.mean (fun bits : Fin b → Bool => f (prefixBits k bits)) = Weights.mean f := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [prefixBits_eq hk]
  exact (Weights.mean_equiv (Fin.appendEquiv (α := Bool) k t).symm
    (fun x => f x.1)).trans (mean_fst f)

/-- One common tape gives precisely the required PMF whenever the draw fits. -/
theorem paddedDraw_eq (h : bitCount n p r ≤ budget n H r) :
    (Mixture.uniform (Fin (budget n H r) → Bool)).map (paddedDraw n p H r) =
      residues n p r := by
  apply PMF.ext
  intro z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [← eventProb_singleton, ← eventProb_singleton, residues, uniform_map_prob, uniform_map_prob]
  exact mean_prefixBits h (fun bits => Weights.hit {z} (draw n p r bits))

/-- Replace the residue draw by a uniform tape whose length depends on `H`
and the dimension and attempt count alone. -/
noncomputable def paddedDraws (n H r : ℕ) : Mixture.Draws n PMF :=
  { Mixture.exactDraws n with residues := fun p _ =>
      (Mixture.uniform (Fin (budget n H r) → Bool)).map (paddedDraw n p H r) }

/-- The fixed budget suffices for every modulus reached from a valid first bin. -/
theorem padded_inRange_eq (K : Mixture.Kernel n PMF) (H r : ℕ) {u : ℕ} (hu : u ≤ H) (j : ℕ) :
    Mixture.inRange (paddedDraws n H r) K (u + 16) j =
      Mixture.inRange (draws n r) K (u + 16) j := by
  unfold Mixture.inRange
  apply congrArg (PMF.bind ((Mixture.exactDraws n).word (u + 16)))
  funext t
  let p := Range.candidate (u + 16) t
  let : NeZero p := ⟨(Mixture.candidate_pos _ t).ne'⟩
  let F := fun z : GFH.Residues n p => (K p z).bind fun c =>
    ((Mixture.exactDraws n).signedWord j).map
      (fun s => Forced.scale (Range.signedCandidate j s) c)
  exact congrArg (fun μ => PMF.bind μ F)
    (paddedDraw_eq (H := H) (candidate_bitCount_le n r hu t))

/-- Reserving the worst-case number of residue bits leaves the entire PMF
unchanged. Invalid bin pairs never use their tape. -/
theorem paddedLaw_eq (K : Mixture.Kernel n PMF) (H r : ℕ) :
    Mixture.run (paddedDraws n H r) K H = law K H r := by
  unfold law Mixture.run
  apply congrArg (PMF.bind ((Mixture.exactDraws n).word (Nat.clog 2 (H + 1))))
  funext u
  apply congrArg (PMF.bind ((Mixture.exactDraws n).word (Nat.clog 2 (H + 1))))
  funext v
  unfold Mixture.atBins
  split
  · rename_i huv
    rw [padded_inRange_eq K H r huv.1]
    rfl
  · rfl

theorem paddedLaw_ge (K : Mixture.Kernel n PMF) (H r : ℕ) (E : Set (Option (Coeff n))) :
    (1 - (1 / 2 : ℝ) ^ r) * eventProb (Mixture.law K H) E ≤
      eventProb (Mixture.run (paddedDraws n H r) K H) E := by
  rw [paddedLaw_eq]
  exact law_ge K H r E

end CVPRelease.Residue
