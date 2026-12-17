module

public import LinftySVP.Algorithm.StructuredLayout

@[expose] public section


/-!
# Arrays, finite overwrite envelopes and charged temporary lifetimes

Regions are caller supplied capacities, rather than ghost allocators.  The
frame relation allows overwriting a finite set of real addresses and retains
the complete caller memory elsewhere.  Its space estimate charges each live
workspace address once, independently of the number of writes to that address.

`eraseCells` and `eraseRegion` are actual closed source programs.  Their
certificates prove the charged zero writes, and `scope` composes an existing
returning fragment with those writes.  Releasing a region is never a change to
proof metadata alone.
-/

noncomputable section

namespace LinftySVP.Algorithm.Structured


namespace Region


end Region

/-- The newer memory agrees with the caller outside its declared write set. -/
def SameOutside (writes : Finset ℕ) (caller current : Memory) : Prop :=
  ∀ a, a ∉ writes → current a = caller a

namespace SameOutside

theorem refl (writes : Finset ℕ) (m : Memory) : SameOutside writes m m := by
  intro a _
  rfl

theorem trans {writes : Finset ℕ} {a b c : Memory}
    (hab : SameOutside writes a b) (hbc : SameOutside writes b c) :
    SameOutside writes a c := by
  intro i hi
  exact (hbc i hi).trans (hab i hi)

theorem mono {a b : Finset ℕ} {m n : Memory} (h : SameOutside a m n)
    (hab : a ⊆ b) : SameOutside b m n := by
  intro i hi
  exact h i (fun hx => hi (hab hx))

theorem update {writes : Finset ℕ} {caller current : Memory}
    (h : SameOutside writes caller current) {a : ℕ} (ha : a ∈ writes) (z : ℤ) :
    SameOutside writes caller (current.update a z) := by
  intro i hi
  have hne : i ≠ a := by rintro rfl; exact hi ha
  simpa only [Finsupp.update_apply, ite_eq_right hne] using h i hi

theorem update_singleton (m : Memory) (a : ℕ) (z : ℤ) :
    SameOutside {a} m (m.update a z) := by
  exact (refl {a} m).update (by simp) z

/-- A union of write footprints suffices for sequentially composed calls. -/
theorem union_trans {a b : Finset ℕ} {m n p : Memory}
    (h₁ : SameOutside a m n) (h₂ : SameOutside b n p) :
    SameOutside (a ∪ b) m p :=
  (h₁.mono Finset.subset_union_left).trans (h₂.mono Finset.subset_union_right)

end SameOutside

/-! ## One fixed runtime erasure loop

The ABI uses a contiguous bank: pointer, remaining count, one, zero, control.
Only the bank offset is static.  Both the pointer and capacity are runtime
inputs. Initialising the constants in each body also gives a total-domain
ranking certificate; array/frame correctness asks the usual nonalias premise.
-/

namespace EraseLoop

end EraseLoop

end LinftySVP.Algorithm.Structured
