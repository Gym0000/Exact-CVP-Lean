import ExactCVP.ReleaseRootPassMemory

/-! Each append touches only its own count and one previously unoccupied ID word. -/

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

def own (p : Bases) (a : Layout u) (side : Fin u → Bool) (i : Fin u) :=
  slot p (a.addr i) (side i)

def used (a : Layout u) (side : Fin u → Bool) (i : Fin u) :=
  (earlier a side i.val (a.addr i) (side i)).length

def dest (p : Bases) (a : Layout u) (side : Fin u → Bool) (i : Fin u) :=
  base p (a.addr i) (side i) + used a side i

def touch (p : Bases) (a : Layout u) (side : Fin u → Bool) (i : Fin u) :=
  insert (own p a side i) (insert (dest p a side i) (rg 28 2))

theorem own_bounds (p : Bases) (a : Layout u) (side : Fin u → Bool) (i : Fin u) :
    p.tmp ≤ own p a side i ∧ own p a side i < p.tmp+2*u :=
  count_mem ..

theorem dest_bounds (r : Ranks a f) (p : Bases) (side : Fin u → Bool) (i : Fin u) :
    p.tmp+2*u ≤ dest p a side i ∧ dest p a side i < p.tmp+4*u := by
  have := r.free side i
  obtain ⟨lo,hi⟩ := base_bounds p (a.addr i) (side i)
  unfold dest used
  omega

theorem touch_sub (r : Ranks a f) : touch p a side i ⊆ scratch p u := by
  intro q h
  obtain ⟨lo,hi⟩ := own_bounds p a side i
  obtain ⟨lo',hi'⟩ := dest_bounds r p side i
  simp only [touch, Finset.mem_insert, mem_rg] at h
  rw [mem_scratch, mem_regs]
  omega

theorem touch_keep (high : 256 < p.tmp) (r : Ranks a f)
    (fr : SameOutside (touch p a side i) m v)
    (q : ℕ) (hq : q ≤ 256) (skip : q < 28 ∨ 30 ≤ q) : v q = m q := by
  have := (own_bounds p a side i).1
  have := (dest_bounds r p side i).1
  exact fr q (by simp only [touch, Finset.mem_insert, mem_rg]; omega)

theorem Cells.before (c : Cells p a side i.val m) (r : Ranks a f)
    (high : 256 < p.tmp) (fr : SameOutside (touch p a side i) m v) (l : Fin u) (d : Bool) :
    WordsAt v (base p (a.addr l) d) (Radix.encode (earlier a side i.val (a.addr l) d)) := by
  apply Radix.ids_iff.mp
  intro j hj
  have ne : base p (a.addr l) d + j ≠ dest p a side i := by
    intro eq
    obtain ⟨addr,sd,len⟩ := r.unique p
      (hj.trans_le (earlier_le r.equal side i.val l d)) (earlier_lt r.equal side i) eq
    rw [addr,sd,len] at hj
    exact Nat.lt_irrefl _ hj
  have := (base_bounds p (a.addr l) d).1
  have := (own_bounds p a side i).2
  exact (fr _ (by simp only [touch, Finset.mem_insert, mem_rg]; omega)).trans
    (Radix.ids_iff.mpr (c.ids l d) j hj)

theorem Cells.push (c : Cells p a side i.val m) (r : Ranks a f)
    (high : 256 < p.tmp) (fr : SameOutside (touch p a side i) m v)
    (count : v (own p a side i) = ((used a side i+1 : ℕ) : ℤ))
    (here : v (dest p a side i) = (i.val : ℤ)) : Cells p a side (i.val+1) v := by
  constructor
  · intro l d
    rw [earlier_succ]
    split
    · next eq =>
      rw [← eq.1, ← eq.2, List.length_append]
      exact count
    · next miss =>
      have ne : slot p (a.addr l) d ≠ own p a side i := by
        intro eq
        have same := Middle.slot_eq.mp eq
        exact miss ⟨same.1.symm,same.2.symm⟩
      have := (dest_bounds r p side i).1
      obtain ⟨lo,hi⟩ := count_mem p (a.addr l) d
      exact (fr _ (by simp only [touch, Finset.mem_insert, mem_rg]; omega)).trans (c.counts l d)
  · intro l d
    rw [earlier_succ]
    split
    · next eq =>
      rw [← eq.1, ← eq.2, Radix.encode, List.map_append]
      apply Burst.append_words (c.before r high fr i (side i))
      rw [Radix.encode, List.length_map]
      exact wordsAt_cons.mpr ⟨here,wordsAt_nil _ _⟩
    · exact c.before r high fr l d

end CVPRelease.RootPass
