import G2.ScalarRounded
import ExactCVP.ReleaseDrawLaw

/-!
# Consecutive blocks on a single finite tape

The function representation fixes the order of all bits. Splitting the tape preserves
normalized counting measure, including when one or both segments have length zero.
The list of blocks below is a specification for the streaming reader.
-/

namespace CVPRelease.Scalar

open GDD.Sampling
open scoped ENNReal

abbrev Tape (n : ℕ) := Fin n → Bool

/-- The first `m` positions. -/
def front (m n : ℕ) (x : Tape (m + n)) : Tape m := fun i => x (i.castAdd n)

/-- The suffix beginning at position `m`. -/
def back (m n : ℕ) (x : Tape (m + n)) : Tape n := fun i => x (i.natAdd m)

theorem uniform_pair (α β : Type) [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    Draw.uniform (α × β) =
      (Draw.uniform α).bind fun a => (Draw.uniform β).map (Prod.mk a) := by
  classical
  apply PMF.ext
  rintro ⟨a, b⟩
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp [Draw.uniform_apply, ENNReal.mul_inv, Fintype.card_ne_zero]
    · intro y hy
      exact ite_eq_right (fun e => hy (Prod.mk.inj e).2.symm)
  · intro x hx
    rw [PMF.map_apply]
    simp [Ne.symm hx]

/-- Cutting and separately postprocessing adjacent segments gives the product law.
The final operation may depend on both processed values. -/
theorem map_split {α β γ : Type} {m n : ℕ}
    (f : Tape m → α) (g : Tape n → β) (k : α → β → γ) :
    (Draw.uniform (Tape (m + n))).map (fun x => k (f (front m n x)) (g (back m n x))) =
      ((Draw.uniform (Tape m)).map f).bind fun a =>
        ((Draw.uniform (Tape n)).map g).map (k a) := by
  have h := Draw.uniform_map_equiv (Fin.appendEquiv (α := Bool) m n).symm
  rw [uniform_pair] at h
  have e := congrArg (PMF.map (fun p => k (f p.1) (g p.2))) h
  rw [PMF.map_comp, PMF.map_bind] at e
  simp only [PMF.map_comp] at e
  rw [PMF.bind_map]
  simp only [PMF.map_comp]
  exact e

/-- Starting bit of block `i` plus the offset within that block. -/
def chunk {w n : ℕ} (x : Tape (n * w)) (i : Fin n) : Tape w :=
  fun j => x ⟨i.val * w + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
    ((Nat.succ_mul i.val w) ▸ Nat.mul_le_mul_right w i.isLt : i.val * w + w ≤ n * w)⟩

/-- All potential rolls in tape order, including those after an early success. -/
def blocks {α : Type} {w : ℕ} (f : Tape w → α) (n : ℕ) (x : Tape (n * w)) : List α :=
  List.ofFn fun i : Fin n => f (chunk x i)

theorem blocks_length {α : Type} {w : ℕ} (f : Tape w → α) (n : ℕ) (x : Tape (n * w)) :
    (blocks f n x).length = n := List.length_ofFn

private theorem blocks_succ {α : Type} {w : ℕ} (f : Tape w → α) (n : ℕ)
    (x : Tape ((n + 1) * w)) (y : Tape (w + n * w))
    (hxy : ∀ i j, i.val = j.val → x i = y j) :
    blocks f (n + 1) x = f (front w (n * w) y) :: blocks f n (back w (n * w) y) := by
  rw [blocks, List.ofFn_succ, blocks]
  congr 1
  · apply congrArg f
    funext j
    apply hxy
    simp
  · apply congrArg List.ofFn
    funext i
    apply congrArg f
    funext j
    apply hxy
    simp [Nat.succ_mul, add_left_comm, add_comm]

/-- Uniformity for arbitrarily many consecutive blocks, with no divisibility,
positivity or injectivity premise on the block decoder. -/
theorem blocks_law {α : Type} {w : ℕ} (f : Tape w → α) (n : ℕ) :
    (Draw.uniform (Tape (n * w))).map (blocks f n) =
      GDD.Prob.iidList ((Draw.uniform (Tape w)).map f) n := by
  induction n with
  | zero =>
    rw [GDD.Prob.iidList_zero]
    exact PMF.map_const _ []
  | succ n ih =>
    have size : (n + 1) * w = w + n * w := (Nat.succ_mul n w).trans (Nat.add_comm _ _)
    let e : Tape ((n + 1) * w) ≃ Tape (w + n * w) :=
      Equiv.arrowCongr (finCongr size) (Equiv.refl Bool)
    have eq : blocks f (n + 1) =
        (fun y => f (front w (n * w) y) :: blocks f n (back w (n * w) y)) ∘ e := by
      funext x
      apply blocks_succ
      intro i j h
      exact congrArg x (Fin.ext h)
    rw [eq, ← PMF.map_comp, Draw.uniform_map_equiv, map_split f (blocks f n) List.cons,
      ih, GDD.Prob.iidList_succ]

/-- Pack a big-endian segment. The remainder is redundant by the packing bound. -/
def word {n : ℕ} (x : Tape n) : Fin (Nat.pow 2 n) :=
  ⟨Pilot.B.pack (List.ofFn x) % Nat.pow 2 n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩

theorem word_eq_ticket {n : ℕ} (x : Tape n) : word x = Draw.ticket x :=
  Fin.ext (Nat.mod_eq_of_lt (Draw.ticket x).isLt)

abbrev Roll (s h : ℕ) := Fin (Nat.pow 2 s) × Fin (Nat.pow 2 h)

/-- An index followed immediately by its own coin word. -/
def unpack (s h : ℕ) (x : Tape (s + h)) : Roll s h :=
  (word (front s h x), word (back s h x))

theorem word_law (n : ℕ) :
    (Draw.uniform (Tape n)).map word = uniformBits n := by
  rw [show @word n = Draw.ticket from funext word_eq_ticket, Draw.ticket_uniform]
  apply PMF.ext
  intro i
  rw [Draw.uniform_apply, Fintype.card_fin, uniformBits_apply]

theorem unpack_law (s h : ℕ) :
    (Draw.uniform (Tape (s + h))).map (unpack s h) = scalarAttemptRoll s h := by
  unfold unpack
  rw [map_split (@word s) (@word h) Prod.mk, word_law, word_law]
  rfl

theorem rolls_law (s h n : ℕ) :
    (Draw.uniform (Tape (n * (s + h)))).map (blocks (unpack s h) n) =
      GDD.Prob.iidList (scalarAttemptRoll s h) n := by
  rw [blocks_law, unpack_law]

end CVPRelease.Scalar
