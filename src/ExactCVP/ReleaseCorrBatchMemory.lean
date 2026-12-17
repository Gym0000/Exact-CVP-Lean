import ExactCVP.ReleaseCorrBatchEmit

/-! # Replacing just the current point, with no workspace assumptions -/

namespace CVPRelease.CorrBatch

open LinftySVP.Algorithm (Memory bits)
open LinftySVP.Algorithm.Structured (SameOutside)
open CVPBase.Distance.Rows (Layout)
open Spec (Coeff Basis)
open Correction (Ready count)
open CVP.FixedMoves (walk)
open Edge (RowAt)

variable {m n p q a k cp up base cap : ℕ}
  {B : Basis m n} {t : Fin m → ℚ} {us : List (Coeff n)} {c x : Coeff n}
  {l : Layout} {u v : Memory}

/-- Supply a new point by writing cp, while permitting scratch in the
gap. The old point need not satisfy any magnitude bound. -/
theorem replace_point (r : Ready B t c us l base cp up u)
    (regs : ∀ i, 18 ≤ i → i < 28 → v i = u i)
    (keep : ∀ i, base ≤ i → (i < cp ∨ cp+n ≤ i) → v i = u i)
    (row : RowAt v cp x) : Ready B t x us l base cp up v := by
  have src := r.input.source
  have room := r.room
  have hi := r.high
  refine r.replace ⟨regs, ?_, ?_, ?_, row, ?_⟩
  · intro j hj
    exact keep _ (by omega) (.inl (by omega))
  · intro i j
    have := src.matrixLow
    exact (keep _ (by omega) (r.input.separate.matrix i j)).trans (src.matrix i j)
  · intro i
    have := src.targetLow
    exact (keep _ (by omega) (r.input.separate.target i)).trans (src.target i)
  · intro i hi j
    have := src.movesLow
    exact keep _ (by omega) (r.input.separate.moves i hi j)

theorem keep_ready (r : Ready B t c us l base cp up u)
    (regs : ∀ i, 18 ≤ i → i < 28 → v i = u i)
    (keep : ∀ i, base ≤ i → v i = u i) : Ready B t c us l base cp up v := by
  have := r.room
  have := r.high
  exact replace_point r regs (fun i hi _ => keep i hi)
    (fun j => (keep _ (by omega)).trans (r.input.source.current j))

/-- The full spill slot is available on every visit. -/
structure Resident (B : Basis m n) (t : Fin m → ℚ) (us : List (Coeff n)) (l : Layout)
    (base cp up cap : ℕ) (u : Memory) : Prop where
  high : 258 ≤ base
  spill : base+count us+9 < l.coeff
  fuel : u 28 = ↑cap
  ready : ∃ c, Ready B t c us l base cp up u

namespace Resident

variable (r : Resident B t us l base cp up cap u)
include r

theorem lower : base ≤ cp := by
  obtain ⟨_, h⟩ := r.ready
  have := h.room
  have := h.high
  omega

theorem keep (low : ∀ i, 18 ≤ i → i ≤ 28 → v i = u i)
    (high : ∀ i, base ≤ i → v i = u i) :
    Resident B t us l base cp up cap v := by
  obtain ⟨c, h⟩ := r.ready
  exact ⟨r.high, r.spill, (low 28 (by decide) le_rfl).trans r.fuel, c,
    keep_ready h (fun i hi lt => low i hi lt.le) high⟩

theorem loaded (fr : SameOutside (loadSet cp n) u v) (row : RowAt v cp x) :
    Ready B t x us l base cp up v ∧ v 28 = ↑cap := by
  have := r.high
  have := r.lower
  obtain ⟨_, h⟩ := r.ready
  refine ⟨replace_point h (fun i _ _ => fr i ?_) (fun i _ _ => fr i ?_) row, (fr _ ?_).trans r.fuel⟩ <;>
    rw [mem_loadSet] <;> omega

end Resident

/-- Both buffers are contained in the half-open gap. They can occur
in either order, with no padding, and may be empty. -/
structure Buffers (base p q N n : ℕ) : Prop where
  input : 258 ≤ p
  output : 258 ≤ q
  inputEnd : p+N*n ≤ base
  outputEnd : q+N*n ≤ base
  apart : p+N*n ≤ q ∨ q+N*n ≤ p

theorem Buffers.step {d : ℕ} (b : Buffers base p q (k+1) n) (le : d ≤ 1) :
    Buffers base (p+n) (q+d*n) k n := by
  have := Nat.mul_le_mul_right n le
  obtain ⟨_, _, h, g, sep⟩ := b
  rw [Nat.succ_mul] at h g sep
  rw [Nat.one_mul] at this
  constructor <;> omega

/-- The maximum input magnitude width, over every occurrence and coordinate.
An empty family of coordinates has supremum zero. -/
def inputWidth (roots us : List (Coeff n)) : ℕ :=
  CVP.ResidentPack.coeffWidth 0 (roots ++ us)

theorem root_bits {xs : List (Coeff n)} (hx : x ∈ xs) (us : List (Coeff n)) (i : Fin n) :
    bits (x i) ≤ inputWidth xs us :=
  CVP.ResidentPack.coeff_bits 0 (xs ++ us) x
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx))) i

theorem move_bits (xs : List (Coeff n)) (hx : x ∈ us) (i : Fin n) :
    bits (x i) ≤ inputWidth xs us :=
  CVP.ResidentPack.coeff_bits 0 (xs ++ us) x
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx))) i

theorem terminal_bits {b : ℕ} (hc : ∀ i, bits (c i) ≤ b)
    (hu : ∀ y ∈ us, ∀ i, bits (y i) ≤ b) (i : Fin n) :
    bits (walk B t us c cap i) ≤ b + (2*cap+1).size := by
  refine CVP.FixedMoves.walk_bits B t c us hc ?_ cap i
  intro y hy j
  rcases List.mem_cons.mp hy with rfl | hy
  · exact Nat.zero_le _
  · exact hu y hy j

end CVPRelease.CorrBatch
#print axioms CVPRelease.CorrBatch.replace_point
#print axioms CVPRelease.CorrBatch.terminal_bits
