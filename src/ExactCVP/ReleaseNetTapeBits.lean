import ExactCVP.ReleaseMoves
import ExactCVP.ReleaseResidue
import ExactCVP.ReleaseDrawLaw
import ExactCVP.ReleaseRect

/-!
# Finite words for a movement draw

A split exposes two consecutive intervals. The functions used at run time
work directly on bit indices. Equivalences are needed only for the law.
-/

namespace CVPRelease.NetTape

abbrev Bits (k : ℕ) := Fin k → Bool

variable {k b : ℕ}

/-- The first block occupies indices below `a`. The second starts at `a`. -/
def split (a b : ℕ) (x : Bits (a + b)) : Bits a × Bits b :=
  (fun i => x (i.castAdd b), fun i => x (i.natAdd a))

private theorem word_bound (x : Bits k) : Weights.Pure.word x < Nat.pow 2 k := by
  induction k with
  | zero => exact Nat.succ_pos 0
  | succ k ih =>
    have h := ih (fun i => x i.succ)
    change (if x Weights.Pure.first then
        Nat.pow 2 k + Weights.Pure.word (fun i : Fin k => x i.succ)
      else Weights.Pure.word (fun i : Fin k => x i.succ)) < Nat.pow 2 k * 2
    rw [Nat.mul_two]
    split
    · exact Nat.add_lt_add_left h _
    · exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

/-- Big-endian conversion, including the empty word at width zero. -/
def word (x : Bits k) : Fin (Nat.pow 2 k) :=
  ⟨Weights.Pure.word x, word_bound x⟩

/-- Read only the chosen prefix of a reserved block. -/
def offset (k : ℕ) (x : Bits b) : Fin (Nat.pow 2 k) :=
  word (Residue.prefixBits k x)

/-- Read one sign bit followed by the selected number of magnitude bits. -/
def signed (j : ℕ) (x : Bits (b + 1)) : Bool × Fin (Nat.pow 2 j) :=
  (x Weights.Pure.first, offset j (fun i : Fin b => x i.succ))

theorem word_bijective (k : ℕ) : Function.Bijective (@word k) := by
  have he : @word k = fun x => ⟨Weights.word x, Weights.word_lt x⟩ :=
    funext fun x => Fin.ext (Weights.Pure.word_eq x)
  rw [he]
  exact Weights.word_bijective k

open Draw

/-- A uniform pair has independent uniform components. -/
theorem uniform_prod (α β : Type) [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    uniform (α × β) = (uniform α).bind fun a => (uniform β).map (Prod.mk a) := by
  classical
  apply PMF.ext
  rintro ⟨a, b⟩
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp [uniform_apply, ENNReal.mul_inv]
    · intro y hy
      exact ite_eq_right (fun h => hy (Prod.mk.inj h).2.symm)
  · intro x hx
    rw [PMF.map_apply]
    simp [Ne.symm hx]

/-- Split at a fixed index, keeping the complete law of the continuation. -/
theorem split_bind {α : Type*} (a b : ℕ) (f : Bits a → Bits b → PMF α) :
    ((uniform (Bits (a + b))).map (split a b)).bind (Function.uncurry f) =
      (uniform (Bits a)).bind fun x => (uniform (Bits b)).bind (f x) := by
  have h : (uniform (Bits (a + b))).map (split a b) = uniform (Bits a × Bits b) :=
    uniform_map_equiv (Fin.appendEquiv (α := Bool) a b).symm
  rw [h, uniform_prod, PMF.bind_bind]
  simp only [PMF.bind_map]
  rfl

/-- Discarding a suffix preserves the full uniform law, even at width zero. -/
theorem prefix_uniform (hk : k ≤ b) :
    (uniform (Bits b)).map (Residue.prefixBits k) = uniform (Bits k) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h := split_bind k r (fun x _ => PMF.pure x)
  rw [PMF.bind_map] at h
  simp only [PMF.bind_const, PMF.bind_pure] at h
  have he : (@Residue.prefixBits (k + r) k) = fun x => (split k r x).1 :=
    funext fun x => Residue.prefixBits_eq hk x
  rw [he]
  exact h

theorem word_uniform (k : ℕ) :
    (uniform (Bits k)).map word = uniform (Fin (2 ^ k)) := by
  let : NeZero (Nat.pow 2 k) := ⟨Nat.ne_of_gt (Nat.two_pow_pos k)⟩
  exact uniform_map_equiv (Equiv.ofBijective word (word_bijective k))

theorem offset_uniform (hk : k ≤ b) :
    (uniform (Bits b)).map (offset k) = uniform (Fin (2 ^ k)) := by
  rw [← word_uniform, ← prefix_uniform hk, PMF.map_comp]
  rfl

/-- The sign is independent of the magnitude, also when the latter uses no bits. -/
theorem signed_uniform (hk : k ≤ b) :
    (uniform (Bits (b + 1))).map (signed k) = uniform (Bool × Fin (2 ^ k)) := by
  let : NeZero (Nat.pow 2 k) := ⟨Nat.ne_of_gt (Nat.two_pow_pos k)⟩
  let e := (Fin.consEquiv (n := k) (fun _ => Bool)).symm.trans
    ((Equiv.refl Bool).prodCongr (Equiv.ofBijective word (word_bijective k)))
  have he : signed (b := b) k = e ∘ Residue.prefixBits (k + 1) := by
    funext x
    rw [Function.comp_apply, Residue.prefixBits_eq (Nat.succ_le_succ hk)]
    unfold signed offset
    rw [Residue.prefixBits_eq hk]
    rfl
  rw [he, ← PMF.map_comp, prefix_uniform (Nat.succ_le_succ hk)]
  exact uniform_map_equiv e

end CVPRelease.NetTape
