import ExactCVP.ReleaseExportHeader

/-!
# Routing the signed checks and composing the copy

The three failures branch to the same zero store. On success the header
itself supplies the initial counter, including the zero-length case.
-/

namespace CVPRelease.Export

open Guest
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {F out cap pc : ℕ} {g : Memory} {xs : List ℕ} {P : Program} {s : State}

/-- All comparisons are signed, before the length is used as a natural. -/
abbrev Valid (cap logLen : ℕ) (z : ℤ) : Prop :=
  0 ≤ z ∧ z ≤ (cap : ℤ) ∧ z ≤ (logLen : ℤ)

def guardSteps (cap : ℕ) (z : ℤ) : ℕ :=
  if z < 0 then 5 else if (cap : ℤ) < z then 6 else 8

def branchCost (pc : ℕ) (z : ℤ) : ℕ := 9 + addressBits (pc+19) + bits z

def guardCost (F pc cap logLen : ℕ) (z : ℤ) : ℕ :=
  let a := probeCost F cap z + branchCost pc (0-z)
  let b := a + branchCost pc (z-cap)
  if z < 0 then a else if (cap : ℤ) < z then b
    else b + countCost logLen z + branchCost pc (z-logLen)

theorem run_guard (pl : Layout P pc) (live : s.halted = false) (start : s.pc = pc)
    (h : Input F out cap g xs s.mem) :
    ∃ t, Trip F P s t (guardSteps cap (g 0)) (guardCost F pc cap xs.length (g 0))
      (writes out 0) [F] ∧
      t.pc = (if Valid cap xs.length (g 0) then pc+8 else pc+19) ∧
      t.mem 223 = g 0 ∧ t.mem 224 = 0 := by
  obtain ⟨v, probe, vp, len, zero, neg, large⟩ := run_probe pl live start h
  have hf := h.base
  let x := testState 225 (pc+19) v
  have a : Trip F P v x 1 (branchCost pc (0-g 0)) (writes out 0) [] :=
    jump (by omega) probe.live (by rw [vp]; exact pl.neg) neg
  have xp : x.pc = if g 0 < 0 then pc+19 else pc+5 := by
    simp [x, testState_pc, neg, vp]
  by_cases hn : g 0 < 0
  · rw [guardSteps, guardCost]
    simp only [hn, ite_true, ite_eq_right (show ¬Valid cap xs.length (g 0) by unfold Valid; omega)]
    exact ⟨x, probe.join a, by simpa [hn] using xp, len, zero⟩
  rw [ite_eq_right hn] at xp
  let y := testState 226 (pc+19) x
  have b : Trip F P x y 1 (branchCost pc (g 0 - cap)) (writes out 0) [] :=
    jump (by omega) a.live (by rw [xp]; exact pl.oversize) large
  have yp : y.pc = if (cap : ℤ) < g 0 then pc+19 else pc+6 := by
    have reg : x.mem 226 = g 0 - cap := large
    simp [y, testState_pc, reg, xp]
  by_cases hc : (cap : ℤ) < g 0
  · rw [guardSteps, guardCost]
    simp only [hn, hc, ite_false, ite_true,
      ite_eq_right (show ¬Valid cap xs.length (g 0) by unfold Valid; omega)]
    exact ⟨y, (probe.join a).join b, by simpa [hc] using yp, len, zero⟩
  rw [ite_eq_right hc] at yp
  have before := (probe.join a).join b
  obtain ⟨w, count, wp, wl, wz, diff⟩ :=
    run_count pl b.live yp (h.preserve (Nat.zero_le _) before.frame) len zero
  let t := testState 227 (pc+19) w
  have c : Trip F P w t 1 (branchCost pc (g 0 - xs.length)) (writes out 0) [] :=
    jump (by omega) count.live (by rw [wp]; exact pl.long) diff
  rw [guardSteps, guardCost]
  simp only [hn, hc, ite_false]
  refine ⟨t, (before.join count).join c, ?_, wl, wz⟩
  rw [show t = testState 227 (pc+19) w from rfl, testState_pc, diff, wp]
  unfold Valid
  split_ifs <;> omega

/-- The exact number of payload cells written. -/
def copied (cap logLen : ℕ) (z : ℤ) : ℕ :=
  if Valid cap logLen z then z.toNat else 0

theorem copied_le (cap logLen : ℕ) (z : ℤ) :
    copied cap logLen z ≤ min cap logLen := by
  unfold copied Valid
  split <;> omega

/-- A valid empty reply returns one in register 224. An invalid header
returns zero in both register 224 and the output header. -/
structure Result (out cap logLen : ℕ) (g m : Memory) : Prop where
  status : m 224 = if Valid cap logLen (g 0) then 1 else 0
  header : m out = ↑(copied cap logLen (g 0))
  payload : Payload out (copied cap logLen (g 0)) g m

def steps (cap logLen : ℕ) (z : ℤ) : ℕ :=
  guardSteps cap z + if Valid cap logLen z then 2 + loopSteps z.toNat else 1

def bill (F out pc cap logLen : ℕ) (g : Memory) : ℕ :=
  guardCost F pc cap logLen (g 0) +
    if Valid cap logLen (g 0) then acceptCost out (g 0) + loopCost F out pc (g 0).toNat g
    else rejectCost out

/-- The whole returning interval. Its footprint only includes words that can
be assigned and its trace includes the length, followed by exactly the copy. -/
theorem run_physical (pl : Placed P pc (code pc)) (live : s.halted = false)
    (start : s.pc = pc) (h : Input F out cap g xs s.mem) :
    ∃ t, Trip F P s t (steps cap xs.length (g 0)) (bill F out pc cap xs.length g)
      (writes out (copied cap xs.length (g 0))) (F :: sources F (copied cap xs.length (g 0))) ∧
      t.pc = pc+20 ∧ Result out cap xs.length g t.mem := by
  have parts := layout pl
  obtain ⟨v, guard, vp, len, zero⟩ := run_guard parts live start h
  have inp := h.preserve (Nat.zero_le _) guard.frame
  by_cases ok : Valid cap xs.length (g 0)
  · rw [ite_eq_left ok] at vp
    obtain ⟨y, put, yp, yl, status, header⟩ := run_accept parts guard.live vp inp len
    have input := inp.preserve (Nat.zero_le _) put.frame
    have cast : g 0 = ↑(g 0).toNat := (Int.toNat_of_nonneg ok.1).symm
    have le : (g 0).toNat ≤ cap := by have := ok.2.1; omega
    obtain ⟨t, loop, stop, payload⟩ := run_loop parts put.live yp input (yl.trans cast) le
    have sub := writes_mono (out := out) (Nat.zero_le (g 0).toNat)
    have low := h.low
    refine ⟨t, ?_, stop, ?_⟩
    · simp only [steps, bill, copied, ite_eq_left ok]
      exact (guard.enlarge sub).join ((put.enlarge sub).join (loop.enlarge (loop_sub ..)))
    · constructor
      · rw [ite_eq_left ok, loop.frame _ (by rw [mem_loopWrites]; omega), status]
      · rw [copied, ite_eq_left ok, loop.frame _ (by rw [mem_loopWrites]; omega), header, ← cast]
      · rwa [copied, ite_eq_left ok]
  · rw [ite_eq_right ok] at vp
    obtain ⟨t, put, stop, status, header⟩ := run_reject parts guard.live vp inp zero
    refine ⟨t, ?_, stop, ?_⟩
    · simp only [steps, bill, copied, ite_eq_right ok, sources]
      exact guard.join put
    · constructor
      · rwa [ite_eq_right ok]
      · simpa only [copied, ite_eq_right ok, Nat.cast_zero] using header
      · rw [copied, ite_eq_right ok]
        intro i hi
        omega

end CVPRelease.Export
