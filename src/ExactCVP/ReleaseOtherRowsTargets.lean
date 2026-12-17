import ExactCVP.ReleaseOtherRowsBoundary

/-! # Both translates and the three physical arrays of one orientation -/

namespace CVPRelease.OtherRows

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)

open Spec (Basis Coeff)
open CVPBase.Distance (denominator key)
open Twice (prepare Placement)
open ScoreRAM (wireWidth)

variable {W : Window} {b : Bases} {s z : Memory} {v m n w : ℕ}
  {C : Twice.Cleared m n} {Y : IntTable v n} {h : Fin n → ℤ}

variable {B : Basis m n} {t t₁ t₂ : Fin m → ℚ} {P : Program} {x : State} {H L k : ℕ}

/-- The denominator is shared with all the other rows. Its computation
is external to this text. The wire bound is independent of the number of rows. -/
theorem prepared_bounds (B : Basis m n) (place : Placement t t₁ t₂)
    (hh : Fits k h) (hy : FitsTable k Y) :
    Bounds (wireWidth B t k) (prepare B t t₁ t₂) Y h := by
  have size := Twice.prepare_size B place
  exact ⟨fun i j => (size.matrix i j).trans (le_max_left ..),
    fun j => (hh j).trans (le_max_right ..), fun i j => (hy i j).trans (le_max_right ..),
    fun j => (size.second j).trans (le_max_left ..)⟩

/-- The interpretation of the physical result for either placement.
The only source of the target correction in the program is the second buffer. -/
theorem prepared_placed (place : Placement t t₁ t₂)
    (l : Layout (window H (wireWidth B t k)) b v m n)
    (d : Entry b (prepare B t t₁ t₂) Y h x.mem) (hh : Fits k h) (hy : FitsTable k Y)
    (live : x.halted = false) (code : At P x.pc (rowsProgram x.pc)) (limit : x.pc+76 ≤ L) :
    ∃ z, Execution (window H (wireWidth B t k)) L P x z b (prepare B t t₁ t₂) Y h ∧
      z.time ≤ x.time + bitCost H L v m n (wireWidth B t k) ∧
      ∀ (i : Fin v) (j : Fin m), (z.mem (b.out+i.val*m+j.val) : ℝ) =
        (2 * (denominator B t : ℝ)) * Twice.V B t₂ h (Y i) j := by
  obtain ⟨z, ex, price, _⟩ := rows_bit_cost l d (prepared_bounds B place hh hy) live code limit
  refine ⟨z, ex, price, ?_⟩
  intro i j
  rw [(ex.output.at_index i).2 j]
  exact Twice.V'_real B h place (Y i) j

theorem target_left (d : Result b (prepare B t t 0) Y h z) (i : Fin v) (j : Fin m) :
    z (b.out+i.val*m+j.val) = (prepare B t t 0).image (lifted h (Y i)) j := by
  rw [(d.at_index i).2 j, Twice.Cleared.V']
  unfold lifted
  simp [prepare, CVPBase.Distance.clear]

theorem target_right (d : Result b (prepare B t 0 t) Y h z) (i : Fin v) (j : Fin m) :
    z (b.out+i.val*m+j.val) = (prepare B t 0 t).image (lifted h (Y i)) j -
      2 * CVPBase.Distance.clear (denominator B t) (t j) := by
  rw [(d.at_index i).2 j, Twice.Cleared.V']
  unfold lifted
  simp only [prepare, Twice.inputDen_eq]

variable {r d mid delta : ℕ} {R : Twice.Tables n r d v}

/-- The high buffers for the midpoint and difference can have independent lengths. -/
structure Prior (mid delta : ℕ) (R : Twice.Tables n r d v) (C : Twice.Cleared m n)
    (h : Coeff n) (s : Memory) : Prop where
  midpoints : TableAt s mid (R.wRows C h)
  differences : TableAt s delta (R.zRows C)

structure Three (mid delta : ℕ) (b : Bases) (R : Twice.Tables n r d v) (C : Twice.Cleared m n)
    (h : Coeff n) (s : Memory) : Prop extends Prior mid delta R C h s where
  others : TableAt s b.out (R.vRows C h)
  original : TableAt s b.rows R.other

/-- These two high input tables need no magnitude bounds. The new program
does not consult them. They may lie beyond the active address window. -/
theorem three_placed (l : Layout (window H w) b v m n) (e : Entry b C R.other h x.mem)
    (a : Bounds w C R.other h) (prior : Prior mid delta R C h x.mem)
    (mh : 256 < mid) (dh : 256 < delta)
    (mf : Disjoint (rg mid (r*m)) (payload b v m n))
    (df : Disjoint (rg delta (d*m)) (payload b v m n))
    (live : x.halted = false) (code : At P x.pc (rowsProgram x.pc)) (limit : x.pc+76 ≤ L) :
    ∃ z, Execution (window H w) L P x z b C R.other h ∧
      z.time ≤ x.time + bitCost H L v m n w ∧ Three mid delta b R C h z.mem ∧
      ∀ j ≤ ticks v m n, ∀ y ∈ (run P j x).support, Prior mid delta R C h y.mem := by
  obtain ⟨z, ex, price, _⟩ := rows_bit_cost l e a live code limit
  have keep {s : Memory} (f : Preserved b v m n x.mem s) : Prior mid delta R C h s :=
    ⟨f.table mh mf prior.midpoints, f.table dh df prior.differences⟩
  exact ⟨z, ex, price, ⟨keep (preserved l ex.outside), ex.output.out, ex.output.input.rows⟩,
    fun j hj y hy => keep (ex.preserved j hj y hy)⟩

/-- The three physical words in each coordinate have the common integer
scale for every compatible triple. This is an identity, with no solver call. -/
theorem Three.key (tables : Three mid delta b R (prepare B t t₁ t₂) h z)
    (place : Placement t t₁ t₂) (compat : R.Compatible) (i : Fin r) (j : Fin d) (k : Fin v) :
    (∑ a : Fin m, (z (mid+i.val*m+a.val) + z (delta+j.val*m+a.val) +
      z (b.out+k.val*m+a.val))^2) = 4 * key B t (R.decode h (i,j,k)) := by
  refine Eq.trans ?_ (Twice.score_key B h place (compat i j) (R.other k))
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tables.midpoints i a, tables.differences j a, tables.others k a]
  rfl

#print axioms prepared_placed
#print axioms target_left
#print axioms target_right
#print axioms three_placed
#print axioms Three.key

end CVPRelease.OtherRows
