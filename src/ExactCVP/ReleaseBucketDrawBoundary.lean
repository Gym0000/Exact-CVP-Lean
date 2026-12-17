import ExactCVP.ReleaseBucketDrawLaw

/-! # Empty tapes, empty matrices, and threshold checks -/

namespace CVPRelease.BucketDraw

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TapeRAM

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds

variable {P : LinftySVP.Algorithm.Program} {s : LinftySVP.Algorithm.State} {u n Q b p : ℕ}

theorem k_one : k 1 = 0 := by decide

theorem len_one (n : ℕ) : len 1 n = 0 := by simp [len, k_one]

theorem ticks_one (n : ℕ) : ticks 1 n = 37 := by simp [ticks_eq, k_one, len_one]

/-- At one input row the sole bucket needs no random data. Even at an
intermediate prefix every high cell, including p itself, is unchanged. -/
theorem zero_bits (high : 257 < p) (e : Entry s.mem 1 n Q b p)
    (live : s.halted = false) (placed : At P s.pc (image code s.pc)) :
    Silent P s 37 ∧
    (∀ i ≤ 37, ∀ y ∈ (run P i s).support, ∀ a, 256 < a → y.mem a = s.mem a) ∧
    ∃ y, run P 37 s = PMF.pure y ∧ y.pc = s.pc + 50 ∧ y.halted = false ∧
      Entry y.mem 1 n Q b p ∧ Pilot.B.desc y.mem 1 n 0 Q p p p
        (p+n) (p+n+1) (p+n+2) (p+n+5) (p+n+9) := by
  have schedule := coin_schedule high (by decide) e live placed
  rw [ticks_one, len_one] at schedule
  obtain ⟨_, ret, path⟩ := physical_run (w := win 1 n Q p high)
    ⟨high, le_rfl, le_rfl⟩ (by decide) e live placed
  let t : Tape (len 1 n) := fun _ => false
  have unique : ret = Function.const _ (ret t) := by
    funext a
    apply congrArg ret
    funext i
    have hi := i.isLt
    have := len_one n
    omega
  have returned := path.call.law
  rw [ticks_one, unique, PMF.map_const] at returned
  refine ⟨?_, ?_, ret t, returned, path.call.pc t, path.call.live t,
    entry_frame high (path.call.frame (tapeLaw_mem t)) e, ?_⟩
  · intro i hi y hy a fetch
    obtain ⟨_, j, hj, _⟩ := (schedule i hi y hy a).mp fetch
    omega
  · intro i hi y hy a ha
    have le : i ≤ ticks 1 n := by rwa [ticks_one]
    exact high_frame (path.call.writes.frame i le y hy) a ha
      (by rw [xp_eq, len_one]; omega)
  · simpa [Desc, xp, ep, l, r, h, j, out, k_one, Nat.add_assoc] using path.desc t

/-- When the rank is zero all random digits belong to the offset. -/
theorem rank_zero (high : 257 < p) (pos : 0 < u) (e : Entry s.mem u 0 Q b p)
    (live : s.halted = false) (placed : At P s.pc (image code s.pc)) :
    len u 0 = k u ∧ ep u 0 p = p ∧ xp u 0 p = p + k u ∧
    (run P (15*k u+37) s).map (Draw.observe p (k u)) = Draw.fairBits (k u) ∧
    ∀ y ∈ (run P (15*k u+37) s).support,
      y.mem 206 = (p : ℤ) ∧ y.mem 207 = (p : ℤ) ∧ y.mem 208 = ((p+k u : ℕ) : ℤ) := by
  obtain ⟨_, _, path⟩ := physical_run (w := win u 0 Q p high)
    ⟨high, le_rfl, le_rfl⟩ pos e live placed
  have duration : ticks u 0 = 15*k u + 37 := by rw [ticks_eq]; simp [len]; omega
  have bitsEq : len u 0 = k u := by simp [len]
  rw [← duration]
  refine ⟨bitsEq, by simp [ep], by simp [xp, ep], ?_, ?_⟩
  · exact Eq.mp (congrArg (fun a => (run P (ticks u 0) s).map (Draw.observe p a) =
      Draw.fairBits a) bitsEq) path.tape_marginal
  · intro y hy
    have d := (support_return high pos e live placed hy).desc
    obtain ⟨_, _, _, _, _, off, mat, stop, _⟩ := d
    exact ⟨by simpa [ep] using off, mat, by simpa [xp, ep] using stop⟩

theorem bucket_range (pos : 0 < u) : 2^k u ≤ u ∧ u < 2^k u + 2^k u := by
  refine ⟨cap_le pos le_rfl, ?_⟩
  have bound := Nat.lt_pow_succ_log_self (by decide : 1 < 2) u
  rw [pow_succ, mul_two] at bound
  exact bound

theorem k_pow (i : ℕ) : k (2^i) = i := Nat.log_pow (by decide) _

theorem k_before (i : ℕ) : k (2^(i+1) - 1) = i := by
  have pos : 0 < 2^i := Nat.two_pow_pos i
  have low : 2^i ≤ 2^(i+1)-1 := by rw [pow_succ]; omega
  have high : 2^(i+1)-1 < 2^(i+1) := by omega
  exact Nat.le_antisymm (Nat.le_of_lt_succ
    ((Nat.log_lt_iff_lt_pow (by decide) (by omega : 2^(i+1)-1 ≠ 0)).mpr high))
    ((Nat.le_log_iff_pow_le (by decide) (by omega)).mpr low)

/-- Non-square layout at the lowest legal base. The end of the random
interval coincides with the untouched start of the row buffer. -/
theorem layout_test :
    k 3 = 1 ∧ k 4 = 2 ∧ k 5 = 2 ∧ len 4 3 = 8 ∧ ticks 4 3 = 115 ∧
    ep 4 3 258 = 264 ∧ xp 4 3 258 = 266 ∧ l 4 3 258 = 278 ∧
    r 4 3 258 = 282 ∧ h 4 3 258 = 286 ∧ j 4 3 258 = 298 ∧ out 4 3 258 = 311 := by
  decide

/-- Unequal rows and a distinct two-digit suffix distinguish row and
column order, orientation and the pilot's older offset-first convention. -/
theorem order_test :
    let t : Tape (len 4 3) := ![true, false, false, false, true, true, false, true]
    let φ : Sample 4 3 := Truncate.readDraw t
    let xs : List (Spec.Coeff 3) := [![-1, 2, -3], ![0, 0, 0], ![1, 0, 1], ![-1, 2, -3]]
    let I := BucketOrder.input φ xs []
    (Pilot.B.flat I.a).map Pilot.B.tag = [2, 1, 1, 1, 2, 2] ∧
    (List.ofFn I.e).map Pilot.B.tag = [1, 2] := by
  decide

/-- A supported return of the relocated image at PC 7. The first signed
row starts immediately after the eight draw cells. Scratch, counters, the
old first word and the signed coefficient can all be supplied adversarially. -/
theorem placement_test (initial : LinftySVP.Algorithm.State) (old coeff : ℤ) :
    let m := (((((((initial.mem.update 100 4).update 101 3).update 102 0).update 103 266).update
      104 258).update 258 old).update 266 coeff)
    let start := { initial with pc := 7, mem := m, halted := false }
    let caller := List.replicate 7 (.halt : LinftySVP.Algorithm.Instr) ++ (program 7 ++ [.halt])
    ∃ y ∈ (run caller 115 start).support,
      y.pc = 57 ∧ y.halted = false ∧
      Pilot.B.desc y.mem 4 3 2 0 264 258 266 278 282 286 298 311 ∧
      y.mem 258 = 2 ∧ y.mem 259 = 1 ∧ y.mem 260 = 1 ∧ y.mem 261 = 1 ∧
      y.mem 262 = 2 ∧ y.mem 263 = 2 ∧ y.mem 264 = 1 ∧ y.mem 265 = 2 ∧
      y.mem 266 = coeff := by
  intro m start caller
  have ready : Entry start.mem 4 3 0 266 258 := by
    constructor <;> simp [start, m, Finsupp.update_apply]
  have at7 : At caller 7 (program 7) := by
    intro i hi
    unfold caller
    rw [List.getElem?_append_right (by simp), List.length_replicate,
      Nat.add_sub_cancel_left, List.getElem?_append_left hi]
  have placed : At caller start.pc (image code start.pc) := at7
  obtain ⟨_, ret, path⟩ := physical_run (w := win 4 3 0 258 (by decide))
    ⟨by decide, le_rfl, le_rfl⟩ (by decide) ready rfl placed
  let t : Tape (len 4 3) := ![true, false, false, false, true, true, false, true]
  have tags := path.resident t
  have fr := path.call.frame (tapeLaw_mem t)
  refine ⟨ret t, path.call.physical (tapeLaw_mem t), path.call.pc t, path.call.live t,
    path.desc t,
    (tags ⟨0, by decide⟩).trans (by unfold t; decide),
    (tags ⟨1, by decide⟩).trans (by unfold t; decide),
    (tags ⟨2, by decide⟩).trans (by unfold t; decide),
    (tags ⟨3, by decide⟩).trans (by unfold t; decide),
    (tags ⟨4, by decide⟩).trans (by unfold t; decide),
    (tags ⟨5, by decide⟩).trans (by unfold t; decide),
    (tags ⟨6, by decide⟩).trans (by unfold t; decide),
    (tags ⟨7, by decide⟩).trans (by unfold t; decide), ?_⟩
  rw [high_frame fr 266 (by decide) (Or.inr le_rfl)]
  simp [start, m]

#print axioms zero_bits
#print axioms rank_zero
#print axioms bucket_range
#print axioms k_pow
#print axioms k_before
#print axioms layout_test
#print axioms order_test
#print axioms placement_test

end CVPRelease.BucketDraw
