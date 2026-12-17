import ExactCVP.ReleaseVoteRatePlaced
import ExactCVP.ReleaseVoteRatePadded

/-!
# Boundary checks on the charged expressions and on a placed noisy call
-/

namespace CVPRelease.VoteRate.Boundary

open LinftySVP.Algorithm CVP.Checks.AVW.Minimum CVPRelease.Flow
open VoteEnter (guestCharge charge window capacity)
open VoteEnter.Boundary (highQuery last caller host)

private theorem destination_width {i : ℕ} (hi : i < 599) (j : ℕ)
    (lo : 2^j ≤ 599 + 2*i) (up : 599 + 2*i < 2^(j+1)) :
    addressBits (Clear.dest 599 (List.range 599) i) + 1 = j+2 := by
  have index : (List.range 599)[i]? = some i := by
    rw [List.getElem?_eq_getElem (by simpa only [List.length_range] using hi), List.getElem_range]
  rw [Clear.dest, index, Option.getD_some]
  change (599 + 2*i).size + 1 = j+2
  have := Nat.lt_size.mpr lo
  have := Nat.size_le.mpr up
  omega

/-- The installed journal crosses a power of two at index 213.
The first 213 entries cost eleven each and the rest cost twelve. -/
theorem minimum_log : Guest.logBits 599 (List.range 599) = 6975 := by
  let f := fun i => addressBits (Clear.dest 599 (List.range 599) i) + 1
  have first : (∑ i ∈ Finset.range 213, f i) = ∑ _i ∈ Finset.range 213, 11 := by
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    exact destination_width (i := i) (by omega) 9 (by omega) (by omega)
  have last : (∑ i ∈ Finset.range 386, f (213+i)) = ∑ _i ∈ Finset.range 386, 12 := by
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    exact destination_width (i := 213+i) (by omega) 10 (by omega) (by omega)
  rw [← Clear.physicalBits_logBits, List.length_range]
  change (∑ i ∈ Finset.range (213+386), f i) = _
  rw [Finset.sum_range_add, first, last]
  simp

theorem minimum_guest_time :
    (guestCharge [] (fun _ => 0) (Signed.precision 0) 599 0 0 2).time = 1384603174 := by
  simp only [guestCharge, Repeat.time, BoolCall.time, Verdict.allowance, Invoke.allowance,
    List.length_range, show capacity 2 - 1 + 1 = 599 by decide, minimum_log]
  decide

/-- The price itself is defined at zero guest time, height and PC,
independently of whether a guest could meet such a time allowance. -/
theorem minimum_counters :
    let g := guestCharge [] (fun _ => 0) (Signed.precision 0) 599 0 0 2
    let e := charge (window 0 2 0) 0 2
    capacity 2 = 599 ∧ Vote.repetitions (Signed.precision 0) = 208 ∧
    e.ticks = 4846 ∧ e.time = 404892992 ∧
    g.ticks = 2751643 ∧ g.ticks + e.ticks = 2756489 ∧ g.time + e.time = 1789496166 := by
  intro g e
  have time : g.time = 1384603174 := minimum_guest_time
  rw [time]
  decide

/-- A solver bound with a strict drop just after the padded side. Height
attains its cap, dominates the original side and causes padding to eight.
The solver exponent is negative and the weakened exponent is exactly two. -/
theorem falling_time (Z : Program) (pc : ℕ) :
    let T := fun a : ℕ => if a = 8 then 1 else 0
    let g := guestCharge Z T (Signed.precision 5) 17825 454 pc 8
    let e := charge (window 5 8 454) pc 8
    let C := paddedCoefficient 8 1 1 (addressBits 17825) (addressBits pc) Z.length
    padSize 1 5 = 8 ∧ 454 + capacity 8 = 17825 ∧ T 9 < T 8 ∧
    (↑(g.time + e.time) : ℝ) ≤ C ∧ (↑(g.ticks + e.ticks) : ℝ) ≤ C := by
  intro T g e C
  have rate (a : ℕ) (_ : 2 ≤ a) : (T a : ℝ) ≤ (8 : ℕ) * (a : ℝ) ^ (3 - (4 : ℝ)) := by
    by_cases hit : a = 8
    · subst a
      norm_num [T]
    · rw [show T a = 0 from ite_eq_right hit, Nat.cast_zero]
      positivity
  have bill := padded_rate (N := 1) (h := 5) (w := 1) (p := 454) (F := 17825) (θ := 1)
    (T := T) (K := 8) Z pc rate one_pos (by norm_num) one_pos (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp only [Nat.cast_one, Real.one_rpow, mul_one, show padSize 1 5 = 8 by decide,
    show (1 : ℕ).size = 1 by decide] at bill
  exact bill

private theorem both_return {x : List Bool} {μ : PMF (Exit Bool)} {k : ℕ}
    (law : μ.map Exit.value = Vote.repeated Adaptive.Noisy.guest x (Adaptive.Noisy.budget x)
      (Vote.repetitions k)) (a : Bool) : a ∈ (μ.map Exit.value).support := by
  rw [law]
  exact Adaptive.Noisy.both_votes x k a

/-- The caller may leave every scratch word dirty. The exact-fit wire
reservation ends at 873. A malformed standalone reply has positive support,
and both physical majority results return live at the same continuation. -/
theorem dirty_votes (old : ℤ) :
    let x := Signed.wire highQuery
    let k := Signed.precision 2
    let s := caller last 32767 k old
    let H := host Adaptive.Noisy.guest [.const 229 (-1)]
    let t := Adaptive.Noisy.budget x
    let u := inputSize 2 (addressBits 873) (addressBits 122) Adaptive.Noisy.guest.length
      (addressBits t) (2 : ℕ).size
    let B := coefficient u * (2^2 + t)
    (∃ z ∈ (execute Adaptive.Noisy.guest x (t+1)).support, ¬ WellFormedBuffer z.mem) ∧
    ∃ μ : PMF (Exit Bool), Segment H s B μ ∧
      ∀ a : Bool, ∃ y ∈ μ.support, y.state.mem 229 = Verdict.word a ∧
        y.state.pc = 274 ∧ y.state.halted = false ∧ Guest.Clean 873 y.state.mem ∧
        y.ticks ≤ B ∧ y.state.time ≤ s.time + B ∧ y.state.peak ≤ s.peak + 2*B := by
  intro x k s H t u B
  have pending := VoteEnter.Boundary.fixture VoteEnter.Boundary.last_valid rfl
    (r := 32767) (by decide) k old
  have here := VoteEnter.Boundary.host_placed Adaptive.Noisy.guest [.const 229 (-1)]
  have well := VoteEnter.Boundary.relocate_well (VoteEnter.Boundary.memory last 32767 k old) 3
  obtain ⟨_, μ, _, _, _, _, call, _, segment, all⟩ :=
    placed_call (s := s) (H := H) (fun _ => t) pending rfl well here (Adaptive.Noisy.trial x)
  refine ⟨⟨_, Adaptive.Noisy.malformed x⟩, _, segment, ?_⟩
  intro a
  have seen := both_return (x := x) (k := k) call.law a
  obtain ⟨y, hy, out⟩ := (PMF.mem_support_map_iff ..).mp seen
  obtain ⟨fuel, time, peak, next, _, saved⟩ := all y hy
  have back := call.valid y hy
  rw [VoteEnter.linked_length] at next
  exact ⟨Exit.after (VoteEnter.cost highQuery) y, (PMF.mem_support_map_iff ..).mpr ⟨y, hy, rfl⟩,
    back.bit.trans (congrArg _ out), next, back.live, saved.clean, fuel, time, peak⟩

#print axioms Adaptive.Noisy.guest
#print axioms VoteEnter.Boundary.host
#print axioms destination_width
#print axioms minimum_log
#print axioms minimum_guest_time
#print axioms minimum_counters
#print axioms both_return
#print axioms falling_time
#print axioms dirty_votes

end CVPRelease.VoteRate.Boundary
