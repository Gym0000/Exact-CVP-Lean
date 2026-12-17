import ExactCVP.ReleaseRootPassCode

/-! Interval ownership, count cells and the two uninitialized ID lanes. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.RootPass

open Chronology
open Slots (Exact)
open Middle (Bases byHome slot)

variable {w : Window} {u B b k j n : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {f : Fin u → ℕ}
    {i l x y : Fin u} {d e : Bool} {hs : List (Hit u)}

/-- Exactly the static interval laws used by the physical scan. -/
structure Ranks (a : Layout u) (f : Fin u → ℕ) : Prop where
  equal : a.Exact f
  bound : ∀ i, (a.addr i).val + Slots.multiplicity f (f i) ≤ u
  separated : ∀ i l, f i < f l →
    (a.addr i).val + Slots.multiplicity f (f i) ≤ (a.addr l).val

theorem canonical (f : Fin u → ℕ) : Ranks (byHome f) f :=
  ⟨Middle.byHome_exact f, Slots.home_bound f, fun _ _ => Slots.ordered_intervals⟩

theorem of_partition {ys : List (Fin u)} (part : Slots.Partition f ys a.home) :
    Ranks a f := ⟨part.equal, part.bound, part.separated⟩

theorem Ranks.length (r : Ranks a f) (side : Fin u → Bool) (k : ℕ) (i : Fin u) (d : Bool) :
    (a.addr i).val + (earlier a side k (a.addr i) d).length ≤ u :=
  (Nat.add_le_add_left (earlier_le r.equal side k i d) _).trans (r.bound i)

theorem Ranks.free (r : Ranks a f) (side : Fin u → Bool) (i : Fin u) :
    (a.addr i).val + (earlier a side i.val (a.addr i) (side i)).length < u :=
  (Nat.add_lt_add_left (earlier_lt r.equal side i) _).trans_le (r.bound i)

/-- The offset of an ID row is exactly 2*u beyond its count cell. -/
def base (p : Bases) (x : Fin u) (d : Bool) := slot p x d + 2*u

theorem count_mem (p : Bases) (x : Fin u) (d : Bool) :
    p.tmp ≤ slot p x d ∧ slot p x d < p.tmp+2*u :=
  mem_rg.mp (Middle.slot_mem p x d)

theorem base_bounds (p : Bases) (x : Fin u) (d : Bool) :
    p.tmp+2*u ≤ base p x d ∧ base p x d ≤ p.tmp+3*u+x.val := by
  unfold base slot
  split <;> omega

theorem Ranks.unique (r : Ranks a f) (p : Bases)
    (hj : j < Slots.multiplicity f (f i)) (hn : n < Slots.multiplicity f (f l))
    (eq : base p (a.addr i) d + j = base p (a.addr l) e + n) :
    a.addr i = a.addr l ∧ d = e ∧ j = n := by
  have bi := r.bound i
  have bl := r.bound l
  have same : d = e := by
    cases d <;> cases e <;> simp [base, slot] at eq ⊢ <;> omega
  subst e
  have addr : (a.addr i).val + j = (a.addr l).val + n := by
    cases d <;> simp [base, slot] at eq <;> omega
  rcases lt_trichotomy (f i) (f l) with lt | key | gt
  · have := r.separated i l lt
    omega
  · have eq' := (r.equal.addr_eq i l).mpr key
    rw [eq'] at addr
    exact ⟨eq',rfl,Nat.add_left_cancel addr⟩
  · have := r.separated l i gt
    omega

/-- Only occupied ID words are constrained. -/
structure Cells (p : Bases) (a : Layout u) (side : Fin u → Bool) (k : ℕ) (m : Memory) : Prop where
  counts : ∀ i d, m (slot p (a.addr i) d) = ((earlier a side k (a.addr i) d).length : ℤ)
  ids : ∀ i d, WordsAt m (base p (a.addr i) d) (Radix.encode (earlier a side k (a.addr i) d))

theorem Cells.zeros (a : Layout u) (side : Fin u → Bool)
    (h : Pilot.B.SortZeros m p.tmp (2*u)) : Cells p a side 0 m := by
  constructor
  · intro i d
    obtain ⟨lo,hi⟩ := count_mem p (a.addr i) d
    have eq := h (slot p (a.addr i) d - p.tmp) (by omega)
    rw [Nat.add_sub_of_le lo] at eq
    simpa [earlier] using eq
  · intro i d
    apply Radix.ids_iff.mp
    intro j hj
    simp [earlier] at hj

theorem Cells.keep (c : Cells p a side k m) (r : Ranks a f)
    (fr : ∀ q, p.tmp ≤ q → q < p.tmp+4*u → v q = m q) : Cells p a side k v := by
  constructor
  · intro i d
    obtain ⟨lo,hi⟩ := count_mem p (a.addr i) d
    exact (fr _ lo (by omega)).trans (c.counts i d)
  · intro i d
    apply Radix.ids_iff.mp
    intro j hj
    have := r.length side k i d
    obtain ⟨lo,hi⟩ := base_bounds p (a.addr i) d
    exact (fr _ (by omega) (by omega)).trans (Radix.ids_iff.mpr (c.ids i d) j hj)

theorem Cells.low (c : Cells p a side k m) (high : 256 < p.tmp)
    (fr : SameOutside regs m v) : Cells p a side k v := by
  constructor
  · intro i d
    have := (count_mem p (a.addr i) d).1
    exact (fr _ (by rw [mem_regs]; omega)).trans (c.counts i d)
  · intro i d
    apply Radix.ids_iff.mp
    intro j hj
    have := (base_bounds p (a.addr i) d).1
    exact (fr _ (by rw [mem_regs]; omega)).trans (Radix.ids_iff.mpr (c.ids i d) j hj)

theorem Cells.row (c : Cells p a side k m) (i : Fin u) :
    Burst.RowAt m (base p (a.addr i) (!(side i)))
      (Burst.opposite (bank a side k (a.addr i)) (side i)) := by
  rw [other_bank, Burst.RowAt, List.toList_toArray]
  exact c.ids i _

end CVPRelease.RootPass
