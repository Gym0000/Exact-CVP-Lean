import ExactCVP.ReleaseMiddleStores

/-! After initialization each lane address is written at most once.
The conditional partner load occurs exactly after this unique write. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Middle

open Chronology
open Slots (Exact)

open Slots (Access TraceIn blockAccess observe block_trace trace_done trace_more)

variable {w : Window} {u n k j : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {s : Bank u} {hs : List (Hit u)}
    {i x y : Fin u} {b : Bool}

theorem lane_locked (a : Layout u) (side : Fin u → Bool) (s : Bank u) (i : Fin u)
    (x : Fin u) (b : Bool) (seen : lane (s x) b ≠ none) :
    lane ((midStep a side s i).1 x) b ≠ none := by
  by_cases eq : x = a.addr i
  · subst x
    simp only [midStep, Function.update_self, arrive_lane]
    cases e : lane (s (a.addr i)) b with
    | none => exact False.elim (seen e)
    | some _ => simp
  · simpa only [midStep, Function.update_of_ne eq] using seen

theorem lane_filled (a : Layout u) (side : Fin u → Bool) (s : Bank u) (i : Fin u) :
    lane ((midStep a side s i).1 (a.addr i)) (side i) ≠ none := by
  simp only [midStep, Function.update_self, arrive_lane]
  cases lane (s (a.addr i)) (side i) <;> simp

theorem claims_avoid (p : Bases) (a : Layout u) (side : Fin u → Bool)
    (is : List (Fin u)) (seen : lane (s x) b ≠ none) :
    slot p x b ∉ claims p a side s is := by
  induction is generalizing s with
  | nil => simp [claims]
  | cons i is ih =>
    rw [claims, List.mem_append]
    refine not_or.mpr ⟨?_, ih (lane_locked a side s i x b seen)⟩
    unfold claimStore
    split
    · next empty =>
      intro mem
      obtain ⟨rfl,rfl⟩ := slot_eq.mp (List.mem_singleton.mp mem)
      exact seen empty
    · simp

theorem claims_once (p : Bases) (a : Layout u) (side : Fin u → Bool)
    (s : Bank u) (is : List (Fin u)) :
    (claims p a side s is).Nodup ∧ (claims p a side s is).length = freshCount a side s is := by
  induction is generalizing s with
  | nil => exact ⟨.nil,rfl⟩
  | cons i is ih =>
    obtain ⟨unique,len⟩ := ih (midStep a side s i).1
    have absent := claims_avoid p a side is (lane_filled a side s i)
    rw [claims, freshCount]
    by_cases eq : lane (s (a.addr i)) (side i) = none
    · simp [claimStore, eq, unique, absent, len, Nat.add_comm]
    · simp [claimStore, eq, unique, len]

theorem scratch_once (sp : Space w p u) (a : Layout u) (side : Fin u → Bool) :
    let written := inRegion p.tmp (2*u) (scanAccess p a side)
    written.Nodup ∧ written.length = stores a side := by
  have eq := (remaining_regions sp a side (fun _ => .blank) (List.finRange u)
    (n := 0) (by simp)).1
  change inRegion p.tmp (2*u) (scanAccess p a side) = _ at eq
  rw [eq]
  exact claims_once _ _ _ _ _

/-- Indirect operations for one occurrence, with all intervening register
instructions and transfers removed. The repeat branch ends at the probe. -/
def rowIO (p : Bases) (a : Layout u) (side : Fin u → Bool)
    (s : Bank u) (n : ℕ) (i : Fin u) : List Access :=
  let x := a.addr i
  let b := side i
  [.read (p.home+i.val),.read (p.flags+i.val),.read (slot p x b)] ++
  match lane (s x) b with
  | some _ => []
  | none =>
    [.write (slot p x b),.read (slot p x (!b))] ++
    match lane (s x) (!b) with
    | none => []
    | some _ => [.write (p.out+3*n),.write (p.out+3*n+1),.write (p.out+3*n+2)]

theorem round_indirect (p : Bases) (a : Layout u) (side : Fin u → Bool) (s : Bank u)
    (n : ℕ) (i : Fin u) :
    (roundAccess p a side s n i).filter Slots.indirect = rowIO p a side s n i := by
  simp only [roundAccess, visitAccess, checkAccess, firstAccess, rowIO]
  cases lane (s (a.addr i)) (side i) <;> cases lane (s (a.addr i)) (!(side i)) <;> rfl

def streamIO (p : Bases) (a : Layout u) (side : Fin u → Bool) :
    Bank u → ℕ → List (Fin u) → List Access
  | _, _, [] => []
  | s, n, i :: is =>
    let t := midStep a side s i
    rowIO p a side s n i ++ streamIO p a side t.1 (n+t.2.length) is

theorem remaining_indirect (p : Bases) (a : Layout u) (side : Fin u → Bool)
    (s : Bank u) (n : ℕ) (is : List (Fin u)) :
    (remaining p a side s n is).filter Slots.indirect = streamIO p a side s n is := by
  induction is generalizing s n with
  | nil => rfl
  | cons i is ih =>
    simp only [remaining, List.filter_cons, List.filter_append, round_indirect, ih, streamIO,
      show Slots.indirect .other = false from rfl, Bool.false_eq_true, ite_false, List.filter_nil,
      List.nil_append]

theorem clearing_indirect (p : Bases) (j : ℕ) :
    (clearing p j).filter Slots.indirect = (List.range' p.tmp j).reverse.map Access.write := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp [clearing, List.filter_cons, Slots.indirect, ih, List.range'_eq_map_range, List.range_succ]

theorem schedule_indirect (p : Bases) (a : Layout u) (side : Fin u → Bool) :
    (schedule p a side).filter Slots.indirect =
      (List.range' p.tmp (2*u)).reverse.map Access.write ++
        streamIO p a side (fun _ => .blank) 0 (List.finRange u) := by
  rw [schedule, List.filter_append]
  change (clearing p (2*u)).filter Slots.indirect ++
    (remaining p a side (fun _ => .blank) 0 (List.finRange u)).filter Slots.indirect = _
  rw [clearing_indirect, remaining_indirect]

end CVPRelease.Middle
