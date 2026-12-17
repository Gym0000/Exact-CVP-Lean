import ExactCVP.ReleaseFullTile
import ExactCVP.ReleaseSplit
import ExactCVP.ReleaseChunks
import ExactCVP.ReleaseSignedPrice

/-! # Arithmetic enumeration of the existing rectangular schedule

A row of the outer list product contains the entire product of the second
and third ranges. The proofs below derive the index rule from the two
concatenations in that product. No schedule is materialized by the RAM.
-/
namespace CVPRelease.ScheduleRAM

open CVP.BlockSearch
open Split (BlockId schedule)

structure Positive (a b c T : ℕ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  ht : 0 < T

/-- Length of the inner product, held in 155. -/
def slab (b c T : ℕ) := blocks b T * blocks c T

/-- Number of visits, held unchanged in 156. -/
def count (a b c T : ℕ) := blocks a T * slab b c T

variable {a b c T i : ℕ}

theorem count_eq (a b c T : ℕ) : count a b c T = (schedule a b c T).length := by
  rw [Split.schedule_length, Nat.mul_assoc]
  rfl

theorem count_ceilings (a b c T : ℕ) :
    count a b c T = (a ⌈/⌉ T) * (b ⌈/⌉ T) * (c ⌈/⌉ T) := by
  rw [count_eq, Split.schedule_ceilings]

theorem count_bound (a b c T : ℕ) :
    count a b c T * T^3 ≤ (a + T) * (b + T) * (c + T) := by
  rw [count_eq]
  exact Split.schedule_bound ..

theorem Positive.slab_pos (h : Positive a b c T) : 0 < slab b c T :=
  Nat.mul_pos (Chunks.block_count_bounds h.hb h.ht).1 (Chunks.block_count_bounds h.hc h.ht).1

theorem Positive.count_pos (h : Positive a b c T) : 0 < count a b c T :=
  Nat.mul_pos (Chunks.block_count_bounds h.ha h.ht).1 h.slab_pos

theorem Positive.count_le (h : Positive a b c T) : count a b c T ≤ a*b*c := by
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul (Chunks.block_count_bounds h.ha h.ht).2
    (Nat.mul_le_mul (Chunks.block_count_bounds h.hb h.ht).2 (Chunks.block_count_bounds h.hc h.ht).2)

/-- Indexing a concatenation of equal rows. This also handles empty factors. -/
theorem product_at {α β : Type*} {xs : List α} {ys : List β} {x : α} {y : β}
    {r s : ℕ} (hx : xs[r]? = some x) (hy : ys[s]? = some y) :
    (xs ×ˢ ys)[r * ys.length + s]? = some (x,y) := by
  induction xs generalizing r with
  | nil => simp at hx
  | cons z zs ih =>
    rw [List.product_cons]
    cases r with
    | zero =>
      have hs := (List.getElem?_eq_some_iff.mp hy).choose
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (by simpa using hs),
        List.getElem?_map, hy, hx]
      rfl
    | succ r =>
      rw [List.getElem?_cons_succ] at hx
      rw [Nat.succ_mul, List.getElem?_append_right (by rw [List.length_map]; omega),
        List.length_map, show r * ys.length + ys.length + s - ys.length =
          r * ys.length + s by omega]
      exact ih hx

theorem range_at {n : ℕ} (k : Fin n) : (List.finRange n)[k.val]? = some k := by
  rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact k.isLt),
    List.getElem_finRange]
  rfl

/-- Third coordinate varies fastest. -/
def rank (g : BlockId a b c T) :=
  g.1.val * slab b c T + (g.2.1.val * blocks c T + g.2.2.val)

theorem schedule_rank (g : BlockId a b c T) : (schedule a b c T)[rank g]? = some g := by
  have pair := product_at (range_at g.2.1) (range_at g.2.2)
  have triple := product_at (range_at g.1) pair
  simp only [List.length_product, List.length_finRange] at triple
  exact triple

theorem rank_lt (g : BlockId a b c T) : rank g < count a b c T := by
  rw [count_eq]
  exact (List.getElem?_eq_some_iff.mp (schedule_rank g)).choose

/-- Bounds for the untruncated arithmetic outputs of the header. -/
structure InRange (a b c T i : ℕ) : Prop where
  first : i / slab b c T < blocks a T
  second : i % slab b c T / blocks c T < blocks b T
  third : i % slab b c T % blocks c T < blocks c T

theorem Positive.inRange (h : Positive a b c T) (hi : i < count a b c T) :
    InRange a b c T i := by
  have hc := (Chunks.block_count_bounds h.hc h.ht).1
  exact ⟨(Nat.div_lt_iff_lt_mul h.slab_pos).mpr hi,
    (Nat.div_lt_iff_lt_mul hc).mpr (Nat.mod_lt i h.slab_pos), Nat.mod_lt _ hc⟩

/-- The two Euclidean splits used by the loop header. -/
def unrank (i : ℕ) (e : InRange a b c T i) : BlockId a b c T :=
  (⟨i / slab b c T, e.first⟩, ⟨i % slab b c T / blocks c T, e.second⟩,
   ⟨i % slab b c T % blocks c T, e.third⟩)

theorem rank_unrank (h : Positive a b c T) (hi : i < count a b c T) :
    rank (unrank i (h.inRange hi)) = i := by
  dsimp only [rank, unrank]
  rw [Nat.mul_comm (_ / blocks c T), Nat.div_add_mod, Nat.mul_comm, Nat.div_add_mod]

theorem schedule_at (h : Positive a b c T) (hi : i < count a b c T) :
    (schedule a b c T)[i]? = some (unrank i (h.inRange hi)) := by
  have e := schedule_rank (unrank i (h.inRange hi))
  rw [rank_unrank h hi] at e
  exact e

theorem get_schedule (h : Positive a b c T) (hi : i < count a b c T) :
    (schedule a b c T)[i]'(hi.trans_eq (count_eq ..)) = unrank i (h.inRange hi) :=
  (List.getElem?_eq_some_iff.mp (schedule_at h hi)).choose_spec

theorem unrank_rank (h : Positive a b c T) (g : BlockId a b c T) :
    unrank (rank g) (h.inRange (rank_lt g)) = g :=
  Option.some.inj ((schedule_at h (rank_lt g)).symm.trans (schedule_rank g))

/-- Listing just the arithmetic outputs recovers the very same list, in order. -/
theorem enumeration (h : Positive a b c T) :
    List.ofFn (fun j : Fin (count a b c T) => unrank j.val (h.inRange j.isLt)) = schedule a b c T := by
  apply List.ext_getElem (by rw [List.length_ofFn, count_eq])
  intro j hj _
  rw [List.getElem_ofFn]
  rw [List.length_ofFn] at hj
  exact (get_schedule h hj).symm

theorem drop_step (h : Positive a b c T) (hi : i < count a b c T) :
    (schedule a b c T).drop i = unrank i (h.inRange hi) :: (schedule a b c T).drop (i+1) := by
  rw [List.drop_eq_getElem_cons (hi.trans_eq (count_eq ..)), get_schedule h hi]

/-- Even the last visit starts at three genuine source rows. -/
theorem nonempty (h : Positive a b c T) (g : BlockId a b c T) :
    g.1.val*T < a ∧ g.2.1.val*T < b ∧ g.2.2.val*T < c :=
  ⟨Chunks.start_lt h.ha h.ht g.1, Chunks.start_lt h.hb h.ht g.2.1,
   Chunks.start_lt h.hc h.ht g.2.2⟩

#print axioms count
#print axioms rank
#print axioms unrank
#print axioms enumeration
#print axioms nonempty

end CVPRelease.ScheduleRAM
