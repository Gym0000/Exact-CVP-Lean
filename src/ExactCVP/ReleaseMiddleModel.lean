import ExactCVP.ReleaseChronologyMiddle

/-!
# The two first-appearance lanes

The lane indexed by the arriving side is probed first. Only an empty
probe leads to a store and a read of the opposite side. These rules
refine the supplied chronological transition, including its orientation.
-/

namespace CVPRelease.Middle

open Chronology

variable {u : ℕ} {i j x : Fin u} {b : Bool} {c : First u}

def lane (c : First u) (b : Bool) : Option (Fin u) :=
  if b then c.right else c.left

def fill (c : First u) (b : Bool) (i : Fin u) : First u :=
  if b then ⟨c.left, some i⟩ else ⟨some i, c.right⟩

def orient (b : Bool) (i j : Fin u) : Hit u :=
  if b then (i,j,i) else (i,i,j)

def burst (b : Bool) (i : Fin u) (partner : Option (Fin u)) : List (Hit u) :=
  partner.toList.map (orient b i)

theorem lane_fill (c : First u) (b d : Bool) (i : Fin u) :
    lane (fill c b i) d = if d = b then some i else lane c d := by
  cases b <;> cases d <;> rfl

theorem arrive_seen (h : lane c b = some j) (i : Fin u) :
    c.arrive b i = (c, []) := by
  obtain ⟨l,r⟩ := c
  cases b <;> cases l <;> cases r <;> first | rfl | contradiction

theorem arrive_fresh (h : lane c b = none) (i : Fin u) :
    c.arrive b i = (fill c b i, burst b i (lane c (!b))) := by
  obtain ⟨l,r⟩ := c
  cases b <;> cases l <;> cases r <;> first | rfl | contradiction

abbrev Bank (u : ℕ) := Fin u → First u

/-- The final scratch table is determined even at addresses never probed. -/
def finish (a : Layout u) (side : Fin u → Bool) : Bank u → List (Fin u) → Bank u
  | s, [] => s
  | s, i :: is => finish a side (midStep a side s i).1 is

/-- Count stores to the first-appearance table after clearing. -/
def freshCount (a : Layout u) (side : Fin u → Bool) : Bank u → List (Fin u) → ℕ
  | _, [] => 0
  | s, i :: is =>
    (if lane (s (a.addr i)) (side i) = none then 1 else 0) +
      freshCount a side (midStep a side s i).1 is

theorem fresh_le (a : Layout u) (side : Fin u → Bool) (s : Bank u) (is : List (Fin u)) :
    freshCount a side s is ≤ is.length := by
  induction is generalizing s with
  | nil => exact le_rfl
  | cons i is ih =>
    rw [freshCount, List.length_cons]
    have := ih (midStep a side s i).1
    split <;> omega

def Closed (c : First u) : Prop := c.left ≠ none ∧ c.right ≠ none

theorem arrive_closed (c : First u) (b : Bool) (i : Fin u) :
    (Closed c → Closed (c.arrive b i).1) ∧
    (∀ p ∈ (c.arrive b i).2, ¬Closed c ∧ Closed (c.arrive b i).1) := by
  obtain ⟨l,r⟩ := c
  cases b <;> cases l <;> cases r <;> simp [Closed, First.arrive, Option.toList]

/-- A completed address is never served again, even in an arbitrary suffix. -/
theorem distinct_homes (a : Layout u) (side : Fin u → Bool) (s : Bank u)
    (is : List (Fin u)) :
    let ps := (midScan a side s is).out
    (∀ p ∈ ps, ¬Closed (s (a.addr p.1))) ∧
      (ps.map fun p => a.home p.1).Nodup := by
  induction is generalizing s with
  | nil => exact ⟨by simp [midScan, Report.zero], List.nodup_nil⟩
  | cons i is ih =>
    let t := (midStep a side s i).1
    let hs := (midStep a side s i).2
    let qs := (midScan a side t is).out
    obtain ⟨openTail, nd⟩ := ih t
    have cell : t (a.addr i) = ((s (a.addr i)).arrive (side i) i).1 :=
      Function.update_self _ _ _
    have h := arrive_closed (s (a.addr i)) (side i) i
    have one : hs.length ≤ 1 ∧ ∀ p ∈ hs, p.1 = i := (s (a.addr i)).burst _ _
    change (∀ p ∈ hs ++ qs, ¬Closed (s (a.addr p.1))) ∧
      ((hs ++ qs).map fun p => a.home p.1).Nodup
    constructor
    · intro p hp
      rcases List.mem_append.mp hp with front | rest
      · rw [one.2 p front]
        exact (h.2 _ front).1
      · intro cl
        apply openTail p rest
        by_cases eq : a.addr p.1 = a.addr i
        · rw [eq] at cl ⊢
          rw [cell]
          exact h.1 cl
        · simpa only [t, midStep, Function.update_of_ne eq] using cl
    · rw [List.map_append, List.nodup_append]
      refine ⟨?_, nd, ?_⟩
      · apply List.pairwise_iff_getElem.mpr
        intro j k hj hk lt
        rw [List.length_map] at hk
        omega
      intro y hy z hz same
      subst z
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      obtain ⟨q, hq, eq⟩ := List.mem_map.mp hz
      have e : a.addr q.1 = a.addr i := Fin.ext (eq.trans (congrArg a.home (one.2 p hp)))
      apply openTail q hq
      rw [e, cell]
      exact (h.2 _ hp).2

theorem middle_nodup (a : Layout u) (side : Fin u → Bool) :
    ((middlePass a side).out.map fun p => a.home p.1).Nodup :=
  (distinct_homes a side (fun _ => .blank) (List.finRange u)).2

end CVPRelease.Middle
