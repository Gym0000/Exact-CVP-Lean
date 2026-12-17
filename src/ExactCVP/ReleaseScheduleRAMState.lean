import ExactCVP.ReleaseScheduleRAMCode

/-! # Register invariants at the visit boundaries -/
namespace CVPRelease.ScheduleRAM

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open Split (BlockId schedule)
open FullTile (Locations)

/-- The external ABI leaves all scratch, previous block IDs, and the entire
persistent bank unconstrained at startup. -/
structure Inputs (l : Locations) (a b c d T : ℕ) (m : Memory) : Prop where
  lenX : m 100 = (a : ℤ)
  lenY : m 101 = (b : ℤ)
  lenZ : m 102 = (c : ℤ)
  stride : m 103 = (d : ℤ)
  side : m 104 = (T : ℤ)
  x : m 108 = (l.x : ℤ)
  y : m 109 = (l.y : ℤ)
  z : m 110 = (l.z : ℤ)
  pad : m 111 = (l.pad : ℤ)

/-- The permanent copies for index lifting exclude the changing frontier. -/
structure Saved (l : Locations) (a b c d T : ℕ) (m : Memory) : Prop where
  lenX : m 130 = (a : ℤ)
  lenY : m 131 = (b : ℤ)
  lenZ : m 132 = (c : ℤ)
  stride : m 133 = (d : ℤ)
  side : m 134 = (T : ℤ)
  x : m 135 = (l.x : ℤ)
  y : m 136 = (l.y : ℤ)
  z : m 137 = (l.z : ℤ)

structure Counts (a b c T : ℕ) (m : Memory) : Prop where
  x : m 152 = (blocks a T : ℤ)
  y : m 153 = (blocks b T : ℤ)
  z : m 154 = (blocks c T : ℤ)

structure Constants (a b c T : ℕ) (m : Memory) : Prop where
  counts : Counts a b c T m
  inner : m 155 = (slab b c T : ℤ)
  total : m 156 = (count a b c T : ℤ)

/-- This includes the exit pointer, where 150 is exactly zero. -/
structure Current (a b c T i : ℕ) (m : Memory) : Prop where
  constants : Constants a b c T m
  next : m 151 = (i : ℤ)
  left : m 150 = ((count a b c T - i : ℕ) : ℤ)
  le : i ≤ count a b c T

/-- Test on the physical remaining counter at the start of a visit. -/
structure Active (a b c T i : ℕ) (m : Memory) : Prop where
  cur : Current a b c T i m
  pos : 0 < m 150

/-- The live suffix, including the equality with its physical length. -/
structure Remaining (m : Memory) (xs : List (BlockId a b c T)) : Prop where
  suffix_eq : (schedule a b c T).drop (m 151).toNat = xs
  length : m 150 = (xs.length : ℤ)

/-- The descriptor and lifting copies of a single block identifier. -/
structure BlockAt (g : BlockId a b c T) (m : Memory) : Prop where
  gx : m 105 = (g.1.val : ℤ)
  gy : m 106 = (g.2.1.val : ℤ)
  gz : m 107 = (g.2.2.val : ℤ)
  liftX : m 138 = (g.1.val : ℤ)
  liftY : m 139 = (g.2.1.val : ℤ)
  liftZ : m 140 = (g.2.2.val : ℤ)

variable {a b c d T i : ℕ} {m u : Memory} {l : Locations}
  {g : BlockId a b c T} {xs : List (BlockId a b c T)}

theorem Inputs.keep (r : Inputs l a b c d T m)
    (same : ∀ j, (100 ≤ j ∧ j ≤ 104 ∨ 108 ≤ j ∧ j ≤ 111) → u j = m j) :
    Inputs l a b c d T u := by
  cases r
  constructor <;> rw [same _ (by decide)] <;> assumption

theorem Saved.keep (r : Saved l a b c d T m)
    (same : ∀ j, 130 ≤ j → j ≤ 137 → u j = m j) : Saved l a b c d T u := by
  cases r
  constructor <;> rw [same _ (by decide) (by decide)] <;> assumption

theorem Constants.keep (r : Constants a b c T m)
    (same : ∀ j, 152 ≤ j → j ≤ 156 → u j = m j) : Constants a b c T u := by
  rcases r with ⟨⟨_,_,_⟩,_,_⟩
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> rw [same _ (by decide) (by decide)] <;> assumption

theorem Current.keep (r : Current a b c T i m)
    (same : ∀ j, 150 ≤ j → j ≤ 156 → u j = m j) : Current a b c T i u :=
  ⟨r.constants.keep (fun j lo hi => same j (by omega) hi),
    (same _ (by decide) (by decide)).trans r.next,
    (same _ (by decide) (by decide)).trans r.left, r.le⟩

theorem Active.keep (r : Active a b c T i m)
    (same : ∀ j, 150 ≤ j → j ≤ 156 → u j = m j) : Active a b c T i u :=
  ⟨r.cur.keep same, by rw [same _ (by decide) (by decide)]; exact r.pos⟩

theorem BlockAt.keep (r : BlockAt g m)
    (same : ∀ j, (105 ≤ j ∧ j ≤ 107 ∨ 138 ≤ j ∧ j ≤ 140) → u j = m j) :
    BlockAt g u := by
  cases r
  constructor <;> rw [same _ (by decide)] <;> assumption

theorem BlockAt.descriptors (r : BlockAt g m) (x : Inputs l a b c d T m) :
    FullTile.Descriptors l d g m :=
  ⟨x.lenX,x.lenY,x.lenZ,x.stride,x.side,r.gx,r.gy,r.gz,x.x,x.y,x.z,x.pad⟩

theorem Current.balance (r : Current a b c T i m) :
    m 150 + m 151 = (count a b c T : ℤ) := by
  rw [r.left,r.next,← Nat.cast_add,Nat.sub_add_cancel r.le]

theorem Current.remaining (r : Current a b c T i m) :
    Remaining m ((schedule a b c T).drop i) := by
  refine ⟨by rw [r.next,Int.toNat_natCast],?_⟩
  rw [r.left, List.length_drop, ← count_eq]

theorem Current.done_iff (r : Current a b c T i m) :
    m 150 = 0 ↔ i = count a b c T := by
  rw [r.left]
  have := r.le
  omega

theorem Current.active_iff (r : Current a b c T i m) :
    Active a b c T i m ↔ i < count a b c T := by
  constructor
  · intro act
    have := act.pos
    rw [r.left] at this
    omega
  · intro hi
    exact ⟨r, by rw [r.left]; omega⟩

theorem Active.lt (r : Active a b c T i m) : i < count a b c T := r.cur.active_iff.mp r

theorem Active.split (r : Active a b c T i m) (h : Positive a b c T) :
    Remaining m (unrank i (h.inRange r.lt) :: (schedule a b c T).drop (i+1)) := by
  rw [← drop_step h r.lt]
  exact r.cur.remaining

theorem Remaining.at (r : Remaining m (g :: xs)) :
    (schedule a b c T)[(m 151).toNat]? = some g := by
  simpa only [List.head?_drop, List.head?_cons] using congrArg List.head? r.suffix_eq

theorem Remaining.tail (r : Remaining m (g :: xs)) :
    (schedule a b c T).drop ((m 151).toNat+1) = xs := by
  simpa only [List.drop_drop, List.drop_succ_cons, List.drop_zero] using
    congrArg (List.drop 1) r.suffix_eq

/-- The actual identifier is the head of the remaining list. -/
structure Visit (i : ℕ) (g : BlockId a b c T) (m : Memory) : Prop where
  active : Active a b c T i m
  block : BlockAt g m
  rest : Remaining m (g :: (schedule a b c T).drop (i+1))

theorem Visit.index (r : Visit i g m) : (schedule a b c T)[i]? = some g := by
  simpa only [r.active.cur.next, Int.toNat_natCast] using r.rest.at

theorem Visit.unique (r : Visit i g m) : rank g = i := by
  obtain ⟨_,eq⟩ := List.getElem?_eq_some_iff.mp r.index
  obtain ⟨_,eq'⟩ := List.getElem?_eq_some_iff.mp (schedule_rank g)
  exact (Split.schedule_nodup a b c T).getElem_inj_iff.mp (eq'.trans eq.symm)

theorem Visit.descriptors (r : Visit i g m) (x : Inputs l a b c d T m) :
    FullTile.Descriptors l d g m := r.block.descriptors x

theorem Visit.keep (r : Visit i g m)
    (same : ∀ j, 100 ≤ j → j ≤ 159 → u j = m j) : Visit i g u := by
  have keep := r.active.keep (u := u) (fun j lo hi => same j (by omega) (by omega))
  refine ⟨keep,r.block.keep (fun j hj => same j (by omega) (by omega)),?_,?_⟩
  · rw [same 151 (by decide) (by decide)]
    exact r.rest.suffix_eq
  · rw [same 150 (by decide) (by decide)]
    exact r.rest.length

/-- The nonterminal and terminal boundaries use the same invariant. -/
theorem Current.finish (r : Current a b c T i m) (done : m 150 = 0) :
    m 151 = (count a b c T : ℤ) ∧ Remaining (a := a) (b := b) (c := c) (T := T) m [] := by
  have hi := r.done_iff.mp done
  subst i
  refine ⟨r.next,?_⟩
  have rest := r.remaining
  rw [count_eq, List.drop_length] at rest
  exact rest

#print axioms Active.split
#print axioms Visit.unique
#print axioms Current.finish

end CVPRelease.ScheduleRAM
