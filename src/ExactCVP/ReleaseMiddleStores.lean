import ExactCVP.ReleaseMiddleTrace

/-!
# Project the actual instructions to indirect stores

There is one store for each first arrival, followed on a match by the
three stores for its triple. This projection retains their order.
-/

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

def inRegion (base len : ℕ) (xs : List Access) : List ℕ :=
  (xs.filterMap Slots.storeAddress).filter fun q => decide (base ≤ q ∧ q < base+len)

theorem region_append (base len : ℕ) (xs ys : List Access) :
    inRegion base len (xs ++ ys) = inRegion base len xs ++ inRegion base len ys := by
  simp only [inRegion, List.filterMap_append, List.filter_append]

theorem region_other (base len : ℕ) (xs : List Access) :
    inRegion base len (.other :: xs) = inRegion base len xs := rfl

theorem clearing_stores (p : Bases) (j : ℕ) :
    (clearing p j).filterMap Slots.storeAddress = (List.range' p.tmp j).reverse := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp [clearing, Slots.storeAddress, List.filterMap_cons, ih,
      List.range'_eq_map_range, List.range_succ]

theorem clear_stores (p : Bases) (u : ℕ) :
    (clearAccess p u).filterMap Slots.storeAddress = (List.range' p.tmp (2*u)).reverse :=
  clearing_stores _ _

def claimStore (p : Bases) (x : Fin u) (b : Bool) (c : First u) : List ℕ :=
  if lane c b = none then [slot p x b] else []

theorem check_stores (p : Bases) (n : ℕ) (x : Fin u) (b : Bool) (c : First u) (i : Fin u) :
    (checkAccess p n x b c).filterMap Slots.storeAddress = claimStore p x b c ++
      List.range' (p.out+3*n) (3*(c.arrive b i).2.length) := by
  unfold checkAccess claimStore
  cases e : lane c b with
  | some y => rw [arrive_seen e i]; rfl
  | none =>
    rw [arrive_fresh e i]
    unfold firstAccess
    cases lane c (!b) <;> rfl

theorem round_stores (p : Bases) (a : Layout u) (side : Fin u → Bool)
    (s : Bank u) (n : ℕ) (i : Fin u) :
    (roundAccess p a side s n i).filterMap Slots.storeAddress =
      claimStore p (a.addr i) (side i) (s (a.addr i)) ++
      List.range' (p.out+3*n) (3*(midStep a side s i).2.length) := by
  rw [roundAccess, visitAccess, List.filterMap_append, List.filterMap_append,
    check_stores _ _ _ _ _ i]
  simp only [show (inspectAccess p a side i).filterMap Slots.storeAddress = [] from rfl,
    List.nil_append, show [Access.other,Access.other].filterMap Slots.storeAddress = [] from rfl,
    List.append_nil]
  rfl

theorem claim_mem (c : First u) {q : ℕ} (hq : q ∈ claimStore p x b c) :
    p.tmp ≤ q ∧ q < p.tmp+2*u := by
  unfold claimStore at hq
  split at hq
  · rw [List.mem_singleton.mp hq]
    exact mem_rg.mp (slot_mem p x b)
  · contradiction

theorem output_mem (hn : n < u) {q : ℕ}
    (hq : q ∈ List.range' (p.out+3*n) (3*(midStep a side s i).2.length)) :
    p.out ≤ q ∧ q < p.out+3*u := by
  obtain ⟨j,hj,eq⟩ := List.mem_range'.mp hq
  have one : (midStep a side s i).2.length ≤ 1 := (First.burst _ _ _).1
  omega

theorem round_regions (sp : Space w p u) (a : Layout u) (side : Fin u → Bool)
    (s : Bank u) (hn : n < u) (i : Fin u) :
    let row := roundAccess p a side s n i
    inRegion p.tmp (2*u) row = claimStore p (a.addr i) (side i) (s (a.addr i)) ∧
    inRegion p.out (3*u) row = List.range' (p.out+3*n) (3*(midStep a side s i).2.length) := by
  have sep := sp.regions
  unfold apart at sep
  dsimp only [inRegion]
  rw [round_stores, List.filter_append, List.filter_append]
  constructor
  · rw [List.filter_eq_self.mpr (fun q hq => decide_eq_true (claim_mem _ hq)),
      List.filter_eq_nil_iff.mpr (fun q hq => by
        have := output_mem hn hq
        simp only [decide_eq_true_eq]
        omega), List.append_nil]
  · rw [List.filter_eq_nil_iff.mpr (fun q hq => by
        have := claim_mem _ hq
        simp only [decide_eq_true_eq]
        omega), List.filter_eq_self.mpr (fun q hq => decide_eq_true (output_mem hn hq)),
      List.nil_append]

def claims (p : Bases) (a : Layout u) (side : Fin u → Bool) :
    Bank u → List (Fin u) → List ℕ
  | _, [] => []
  | s, i :: is => claimStore p (a.addr i) (side i) (s (a.addr i)) ++
      claims p a side (midStep a side s i).1 is

theorem remaining_regions (sp : Space w p u) (a : Layout u) (side : Fin u → Bool)
    (s : Bank u) (is : List (Fin u)) (bound : n+is.length ≤ u) :
    let xs := remaining p a side s n is
    inRegion p.tmp (2*u) xs = claims p a side s is ∧
    inRegion p.out (3*u) xs = List.range' (p.out+3*n) (3*(midScan a side s is).out.length) := by
  induction is generalizing s n with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is ih =>
    have one : (midStep a side s i).2.length ≤ 1 := (First.burst _ _ _).1
    rw [List.length_cons] at bound
    obtain ⟨tmp,out⟩ := round_regions sp a side s (by omega : n < u) i
    obtain ⟨rt,ro⟩ := ih (midStep a side s i).1 (n := n+(midStep a side s i).2.length) (by omega)
    simp only [remaining, region_other, region_append, tmp, out,
      show ∀ q l, inRegion q l [.other,.other] = [] from fun _ _ => rfl,
      List.nil_append, rt, ro, claims, midScan, Report.step, List.length_append]
    refine ⟨trivial,?_⟩
    rw [Nat.mul_add 3 (midStep a side s i).2.length, show p.out+3*(n+(midStep a side s i).2.length)
      = p.out+3*n+1*(3*(midStep a side s i).2.length) by omega, List.range'_append]

/-- The occupied words, and only those words, in strictly increasing address order. -/
theorem output_stores (sp : Space w p u) (a : Layout u) (side : Fin u → Bool) :
    inRegion p.out (3*u) (schedule p a side) =
      List.range' p.out (3*(middlePass a side).out.length) := by
  have sep := sp.regions
  unfold apart at sep
  have init : inRegion p.out (3*u) (clearAccess p u) = [] := by
    rw [inRegion, clear_stores]
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    obtain ⟨l,hl,eq⟩ := List.mem_range'.mp (List.mem_reverse.mp hq)
    simp only [decide_eq_true_eq]
    omega
  have tail := (remaining_regions sp a side (fun _ => .blank) (List.finRange u)
    (n := 0) (by simp)).2
  rw [schedule, region_append, init, List.nil_append]
  rw [Nat.mul_zero, Nat.add_zero] at tail
  exact tail

end CVPRelease.Middle
