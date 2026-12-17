import ExactCVP.ReleaseTableRows
import ExactCVP.ReleaseFront
import ExactCVP.ReleaseRowGrowth

/-!
# Magnitudes in the online pairing dictionaries

Only the stored coefficients and the operands of an average are bounded here.
The dictionary keys need no size or correctness hypothesis. Widths count bits
of the magnitude, with a separate sign.
-/

namespace CVPRelease.ForestBound

open CVP CVP.IntegerAveraging CVP.PairStream

variable {n N W : ℕ} {x y : Vec n}

/-- A strict bound, including the zero-bit case. -/
def Fits (W : ℕ) (z : Vec n) : Prop := ∀ i, (z i).natAbs < Nat.pow 2 W

theorem fits_iff_size : Fits W x ↔ ∀ i, (x i).natAbs.size ≤ W :=
  forall_congr' fun _ => Nat.size_le.symm

theorem Fits.size (hx : Fits W x) (i : Fin n) : (x i).natAbs.size ≤ W :=
  Nat.size_le.mpr (hx i)

/-- An inclusive bound from the reverse sampler can attain the power of two. -/
theorem fits_of_covered (h : AffineGrowth.Covered x ((2 : ℚ) ^ W)) : Fits (W + 1) x :=
  fits_iff_size.mpr (RowGrowth.size_of_covered h)

/-- The same exponent suffices as an input to the next reverse draw. -/
theorem Fits.covered (hx : Fits W x) : AffineGrowth.Covered x ((2 : ℚ) ^ W) := by
  intro i
  rw [← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast (hx i).le

/-- Both inputs, the temporary sum and the quotient at one matching edge. -/
structure PairFits (W : ℕ) (x y : Vec n) : Prop where
  left : Fits W x
  right : Fits W y
  sum : Fits (W + 1) (fun i => x i + y i)
  average : Fits W (midpoint x y)

theorem PairFits.sum_size (h : PairFits W x y) (i : Fin n) :
    (x i + y i).natAbs.size ≤ W + 1 :=
  h.sum.size i

/-- Integer division stays in the closed interval between the operands,
including for odd negative sums. No assertion of divisibility is needed. -/
theorem pairFits (hx : Fits W x) (hy : Fits W y) : PairFits W x y := by
  refine ⟨hx, hy, fun i => ?_, fun i => ?_⟩
  · rw [Nat.pow_eq, pow_succ, Nat.mul_two]
    exact (Int.natAbs_add_le ..).trans_lt (Nat.add_lt_add (hx i) (hy i))
  · have h := midpoint_bounds x y i
    have h₁ := hx i
    have h₂ := hy i
    omega

/-- A side-tagged arrival, before inserting it into either dictionary. -/
def SideFits (W : ℕ) (v : Vec n ⊕ Vec n) : Prop := Sum.elim (Fits W) (Fits W) v

theorem sideFits (b : Bool) (hx : Fits W x) : SideFits W (onSide b x) := by
  cases b <;> exact hx

/-- Vacant and closed slots carry no payload. -/
def SlotFits (W : ℕ) : Slot (Vec n) → Prop
  | .vacant | .closed => True
  | .waitingLeft z | .waitingRight z => Fits W z

def MiddleFits (W : ℕ) (s : Middle N (Vec n) (Vec n)) : Prop :=
  ∀ k, SlotFits W (s k)

/-- At the root all occurrences on both sides remain live. -/
def BucketFits (W : ℕ) (s : Bucket (Vec n)) : Prop :=
  (∀ z ∈ s.left, Fits W z) ∧ (∀ z ∈ s.right, Fits W z)

/-- This invariant can also be used to resume a nonempty tree. -/
structure Live (W : ℕ) (s : Tree N (Vec n) (Vec n)) : Prop where
  slots : MiddleFits W s.slots
  buckets : ∀ k, BucketFits W (s.buckets k)

theorem live_initial : Live W (initial : Tree N (Vec n) (Vec n)) :=
  ⟨fun _ => trivial, fun _ => ⟨fun _ h => False.elim (List.not_mem_nil h),
    fun _ h => False.elim (List.not_mem_nil h)⟩⟩

/-- Lift a local invariant across the actual single-key update. -/
private theorem keyed_preserves {α β σ κ : Type*} [DecidableEq κ]
    {P : σ → Prop} {Q : β → Prop} (step : σ → α → σ × List β)
    (s : κ → σ) (p : κ × α) (hs : ∀ k, P (s k))
    (hstep : P (step (s p.1) p.2).1 ∧ ∀ z ∈ (step (s p.1) p.2).2, Q z) :
    (∀ k, P ((keyed step s p).1 k)) ∧ ∀ e ∈ (keyed step s p).2, Q e.2 := by
  constructor
  · intro k
    simp only [keyed, Function.update_apply]
    split
    · exact hstep.1
    · exact hs k
  · intro e he
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp he
    exact hstep.2 z hz

theorem middleStep_fits {s : Slot (Vec n)} {v : Vec n ⊕ Vec n}
    (hs : SlotFits W s) (hv : SideFits W v) :
    SlotFits W (middleStep s v).1 ∧ ∀ p ∈ (middleStep s v).2, PairFits W p.1 p.2 := by
  cases s <;> cases v <;>
    simp [middleStep, middle, SlotFits, SideFits] at *
  all_goals first | exact hs | exact hv | exact pairFits hs hv | exact pairFits hv hs

/-- Every match actually returned by the keyed middle operation. -/
theorem keyed_middle {s : Middle N (Vec n) (Vec n)} {p : MidEvent N (Vec n) (Vec n)}
    (hs : MiddleFits W s) (hp : SideFits W p.2) :
    MiddleFits W (keyed middleStep s p).1 ∧
      ∀ e ∈ (keyed middleStep s p).2, PairFits W e.2.1 e.2.2 :=
  keyed_preserves (Q := fun z : Vec n × Vec n => PairFits W z.1 z.2) middleStep s p hs
    (middleStep_fits (hs _) hp)

private theorem append_one {xs : List (Vec n)} (h : ∀ z ∈ xs, Fits W z) (hx : Fits W x) :
    ∀ z ∈ xs ++ [x], Fits W z := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact h z hz
  · rwa [List.mem_singleton.mp hz]

/-- A limiter may discard partners, including the entire opposite bucket. -/
theorem root_fits {s : Bucket (Vec n)} {v : Vec n ⊕ Vec n}
    {limit : List (Vec n) → List (Vec n)} (sub : ∀ xs, limit xs ⊆ xs)
    (hs : BucketFits W s) (hv : SideFits W v) :
    BucketFits W (PairStream.root limit s v).1 ∧
      ∀ p ∈ (PairStream.root limit s v).2, PairFits W p.1 p.2 := by
  cases v with
  | inl a =>
    refine ⟨⟨append_one hs.1 hv, hs.2⟩, ?_⟩
    intro p hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
    exact pairFits hv (hs.2 b (sub _ hb))
  | inr b =>
    refine ⟨⟨hs.1, append_one hs.2 hv⟩, ?_⟩
    intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact pairFits (hs.1 a (sub _ ha)) hv

theorem keyed_root {s : RootKey N (Vec n) → Bucket (Vec n)}
    {p : RootEvent N (Vec n) (Vec n)} {limit : List (Vec n) → List (Vec n)}
    (sub : ∀ xs, limit xs ⊆ xs) (hs : ∀ k, BucketFits W (s k)) (hp : SideFits W p.2) :
    (∀ k, BucketFits W ((keyed (PairStream.root limit) s p).1 k)) ∧
      ∀ e ∈ (keyed (PairStream.root limit) s p).2, PairFits W e.2.1 e.2.2 :=
  keyed_preserves (Q := fun z : Vec n × Vec n => PairFits W z.1 z.2) (PairStream.root limit) s p hs
    (root_fits sub (hs _) hp)

#print axioms Fits
#print axioms PairFits
#print axioms SideFits
#print axioms SlotFits
#print axioms MiddleFits
#print axioms BucketFits
#print axioms Live
#print axioms fits_iff_size
#print axioms Fits.size
#print axioms fits_of_covered
#print axioms Fits.covered
#print axioms PairFits.sum_size
#print axioms pairFits
#print axioms sideFits
#print axioms live_initial
#print axioms keyed_preserves
#print axioms middleStep_fits
#print axioms keyed_middle
#print axioms append_one
#print axioms root_fits
#print axioms keyed_root

end CVPRelease.ForestBound
