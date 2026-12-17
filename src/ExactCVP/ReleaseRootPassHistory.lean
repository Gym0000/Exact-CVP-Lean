import ExactCVP.ReleaseBurst
import ExactCVP.ReleaseMiddle

/-! At a loop boundary every row is a filter of the consumed original IDs.
The prefix length includes the last trigger even if it filled the quota. -/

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

/-- All occurrences on one side of one home, in chronological order. -/
def earlier (a : Layout u) (side : Fin u → Bool) (k : ℕ) (x : Fin u) (d : Bool) :=
  ((List.finRange u).take k).filter fun i => decide (a.addr i = x ∧ side i = d)

def bank (a : Layout u) (side : Fin u → Bool) (k : ℕ) (x : Fin u) : Rows u :=
  ⟨(earlier a side k x false).toArray, (earlier a side k x true).toArray⟩

def lane (r : Rows u) (d : Bool) := if d then r.right else r.left

theorem bank_zero (a : Layout u) (side : Fin u → Bool) :
    bank a side 0 = fun _ => .blank := by
  funext x
  simp [bank, earlier, Rows.blank]

theorem lane_bank (a : Layout u) (side : Fin u → Bool) (k : ℕ) (x : Fin u) (d : Bool) :
    lane (bank a side k x) d = (earlier a side k x d).toArray := by
  cases d <;> rfl

theorem other_bank (a : Layout u) (side : Fin u → Bool) (k : ℕ) (x : Fin u) (d : Bool) :
    Burst.opposite (bank a side k x) d = (earlier a side k x (!d)).toArray := by
  cases d <;> rfl

theorem earlier_succ (a : Layout u) (side : Fin u → Bool) (i x : Fin u) (d : Bool) :
    earlier a side (i.val+1) x d =
      if a.addr i = x ∧ side i = d then earlier a side i.val x d ++ [i]
      else earlier a side i.val x d := by
  have hi : i.val < (List.finRange u).length := by simp
  unfold earlier
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.filter_append]
  split <;> simp_all

theorem bank_step (a : Layout u) (side : Fin u → Bool) (i : Fin u) (b : ℕ) :
    (rootStep a side (bank a side i.val) i b).1 = bank a side (i.val+1) := by
  funext x
  simp only [rootStep, bank, earlier_succ]
  by_cases eq : a.addr i = x
  · subst x
    cases side i <;> simp [Rows.arrive]
  · rw [Function.update_of_ne (Ne.symm eq)]
    simp [eq, bank]

/-- The group size used to reserve the interval counts both sides and
all original IDs. Restricting either the prefix or the side only reduces it. -/
theorem earlier_le (ha : a.Exact f) (side : Fin u → Bool) (k : ℕ) (i : Fin u) (d : Bool) :
    (earlier a side k (a.addr i) d).length ≤ Slots.multiplicity f (f i) := by
  have key (l : Fin u) (hl : l ∈ earlier a side k (a.addr i) d) : f l = f i :=
    (ha.addr_eq l i).mp (of_decide_eq_true (List.mem_filter.mp hl).2).1
  have sub : List.Sublist (earlier a side k (a.addr i) d) (List.finRange u) :=
    (List.filter_sublist ..).trans (List.take_sublist ..)
  have keep : (earlier a side k (a.addr i) d).filter (fun l => f l == f i) =
      earlier a side k (a.addr i) d :=
    List.filter_eq_self.mpr (fun l h => beq_iff_eq.mpr (key l h))
  rw [← keep]
  exact (sub.filter _).length_le

theorem earlier_lt (ha : a.Exact f) (side : Fin u → Bool) (i : Fin u) :
    (earlier a side i.val (a.addr i) (side i)).length < Slots.multiplicity f (f i) := by
  have h := earlier_le ha side (i.val+1) i (side i)
  rw [earlier_succ, ite_eq_left ⟨rfl,rfl⟩, List.length_append] at h
  exact h

end CVPRelease.RootPass
