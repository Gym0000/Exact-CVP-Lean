import ExactCVP.ReleaseShortestRAMCode

/-! The scan invariant identifies the incumbent by ID at every single cut. -/

namespace CVPRelease.ShortestRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)
open ScoreRAM

variable {W : Window} {s y : LinftySVP.Algorithm.Memory} {out w u k : ℕ} {f : Fin u → ℤ} {i j : Fin u}

/-- The scan uses precisely the read-only scores and two accumulator words. -/
structure Holding (out : ℕ) (f : Fin u → ℤ) (k : ℕ) (i : Fin u) (s : LinftySVP.Algorithm.Memory) : Prop where
  resident : Resident out f s
  one : s 32 = 1
  count : s 34 = (k : ℤ)
  index : s 33 = (i.val : ℤ)
  value : s 220 = f i

theorem Holding.control (h : Holding out f k i s) (high : 258 ≤ out) :
    Holding out f k i (s.update ctl 1) := by
  have ctrl : ctl ∈ minWrites := by decide
  refine ⟨h.resident.keep high ((SameOutside.refl _ _).update ctrl 1), ?_, ?_, ?_, ?_⟩ <;>
    simp [show ctl = 256 from rfl, Finsupp.update_apply, h.one, h.count, h.index, h.value]

theorem begin_scan (hu : 0 < u) (high : 258 ≤ out) (finish : out+u ≤ W.hi)
    (h : Resident out f s) (fit : Fits w f) (width : w+1 ≤ (W.env 0).width) :
    ∃ y, ExactRun W (block minInit) s y 4 minWrites ∧
      Holding out f (u-1) (leader f hu (u-(u-1))) y := by
  obtain ⟨y, path, inv⟩ := min_init_exact hu high finish h fit width
  obtain ⟨a, best, idx, value⟩ := inv.winner
  have seen := best.seen
  have eq : a = ⟨0,hu⟩ := Fin.ext (by dsimp; omega)
  rw [show u-(u-1) = 1 by omega, leader_one, ← eq]
  exact ⟨y, path, inv.resident, inv.one, inv.count, idx, value⟩

/-- Only the next score is loaded. The incumbent can be past arbitrarily many zeros. -/
theorem probe (idx : j.val = u-(k+1)) (hk : k < u-1)
    (high : 258 ≤ out) (finish : out+u ≤ W.hi) (h : Holding out f (k+1) i s)
    (fit : Fits w f) (width : w+1 ≤ (W.env 0).width) :
    ∃ a, ExactRun W (block compareOps) s a 5 minWrites ∧ Compared out f k i j a := by
  have wu : LinftySVP.Algorithm.addressBits u ≤ (W.env 0).width := address_word (w := W) (i := u) (by omega)
  have wo : LinftySVP.Algorithm.addressBits out ≤ (W.env 0).width := address_word (w := W) (i := out) (by omega)
  have wj : LinftySVP.Algorithm.addressBits j.val ≤ (W.env 0).width := address_word (w := W) (i := j.val) (by omega)
  have wk : LinftySVP.Algorithm.bits ((k : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have wa : LinftySVP.Algorithm.bits ((out : ℤ)+j.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have one : LinftySVP.Algorithm.bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have diff : (u : ℤ) - (k+1 : ℤ) = (j.val : ℤ) := by omega
  have eff : ((out : ℤ)+j.val).toNat = out+j.val := by omega
  have n35 : out+j.val ≠ 35 := by omega
  have n36 : out+j.val ≠ 36 := by omega
  have := fit i
  have := fit j
  have safe : safeBlock W compareOps s := by
    simp [compareOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, h.resident.count, h.resident.base, h.one, h.count,
      h.value, diff, eff, n35, n36, h.resident.data j, wu, wo, wa, wk, wj, one]
    omega
  have wr : writesIn minWrites compareOps s := by
    simp [compareOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, mem_minWrites]
  have path := ExactRun.ofBlock compareOps safe wr
  refine ⟨_, path, h.resident.keep high path.frame, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [compareOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, h.resident.count,
      h.resident.base, h.one, h.count, h.index, h.value, diff, eff, n35, n36, h.resident.data j]

theorem keep_zero (high : 258 ≤ out) (finish : out+u ≤ W.hi)
    (h : Compared out f k i j s) (off : ¬ 0 < s 36)
    (width : LinftySVP.Algorithm.bits (s 36) ≤ (W.env 0).width) :
    ∃ y, ExactRun W gate s y 4 minWrites ∧ Holding out f k i y := by
  have room : ctl < W.hi := by change 256 < W.hi; omega
  have one : LinftySVP.Algorithm.bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W refresh s := by
    simp [refresh, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction, operands, memoryAddresses, one]
    omega
  have wr : writesIn minWrites refresh s := by
    simp [refresh, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, mem_minWrites]
  have step := ExactRun.ofBlock refresh safe wr
  have path := Build.Trace.ifNonpos (r := 36) (a := improve) off room width
    (by decide : ctl ∈ minWrites)
    (show Build.Trace W minWrites (block refresh) s (evalBlock refresh s) 1 from
      ⟨step.steps, step.frame, step.writes⟩)
  refine ⟨_, ⟨path.steps, path.frame, path.writes⟩, Holding.control ?_ high⟩
  refine ⟨h.resident.keep high step.frame, ?_, ?_, ?_, ?_⟩ <;>
    simp [refresh, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, h.count, h.index, h.value]

theorem gate_positive (room : ctl < W.hi) (on : 0 < s 36)
    (width : LinftySVP.Algorithm.bits (s 36) ≤ (W.env 0).width)
    (step : ExactRun W improve s y 3 minWrites) : ExactRun W gate s y 4 minWrites := by
  have path := Build.Trace.ifPos (r := 36) (b := block refresh) on room width
    (show Build.Trace W minWrites improve s y 3 from ⟨step.steps,step.frame,step.writes⟩)
  exact ⟨path.steps,path.frame,path.writes⟩

theorem gate_exact (high : 258 ≤ out) (finish : out+u ≤ W.hi)
    (h : Compared out f k i j s) (fit : Fits w f) (width : w+1 ≤ (W.env 0).width) :
    ∃ y, ExactRun W gate s y 4 minWrites ∧ Holding out f k (contest f i j) y := by
  have room : ctl < W.hi := by change 256 < W.hi; omega
  have word : LinftySVP.Algorithm.bits (s 36) ≤ (W.env 0).width := by
    rw [h.candidate]
    exact (fit j).trans (Nat.le_of_succ_le width)
  by_cases pos : 0 < f j
  · have on : 0 < s 36 := h.candidate.symm ▸ pos
    have cmp : LinftySVP.Algorithm.bits (s 37) ≤ (W.env 0).width := by
      rw [h.diff]
      exact (bits_sub_bound _ _ (fit i) (fit j)).trans width
    by_cases better : f j < f i
    · rw [contest, ite_eq_left (And.intro pos better)]
      have one : LinftySVP.Algorithm.bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
      have wj : LinftySVP.Algorithm.addressBits j.val ≤ (W.env 0).width := address_word (i := j.val) (by omega)
      have := fit j
      have safe : safeBlock W replaceOps s := by
        simp [replaceOps, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval, operands,
          memoryAddresses, Finsupp.update_apply, h.one, h.next, h.candidate, wj, one]
        omega
      have wr : writesIn minWrites replaceOps s := by
        simp [replaceOps, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, mem_minWrites]
      have hit := improve_yes room (by rw [h.diff]; omega) cmp (ExactRun.ofBlock replaceOps safe wr)
      refine ⟨_, gate_positive room on word hit, h.resident.keep high hit.frame, ?_, ?_, ?_, ?_⟩ <;>
        simp [replaceOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, h.one, h.count,
          h.next, h.candidate]
    · simp only [contest, better, and_false, ite_false]
      refine ⟨_, gate_positive room on word (improve_no room (by rw [h.diff]; omega) cmp), ?_⟩
      exact Holding.control ⟨h.resident,h.one,h.count,h.index,h.value⟩ high
  · simp only [contest, pos, false_and, ite_false]
    exact keep_zero high finish h (by rw [h.candidate]; exact pos) word

theorem scan_step (hu : 0 < u) (high : 258 ≤ out) (finish : out+u ≤ W.hi)
    (fit : Fits w f) (width : w+1 ≤ (W.env 0).width) (hk : k < u-1)
    (inv : Holding out f (k+1) (leader f hu (u-(k+1))) s) :
    ∃ y, ExactRun W scanBody s y 9 minWrites ∧ Holding out f k (leader f hu (u-k)) y := by
  let next : Fin u := ⟨u-(k+1), by omega⟩
  obtain ⟨x, read, cmp⟩ := probe (j := next) rfl hk high finish inv fit width
  obtain ⟨y, check, done⟩ := gate_exact high finish cmp fit width
  rw [show u-k = next.val+1 by dsimp [next]; omega, leader_step]
  exact ⟨y,read.seq check,done⟩

theorem scan_exact (hu : 0 < u) (high : 258 ≤ out) (finish : out+u ≤ W.hi)
    (h : Resident out f s) (fit : Fits w f) (width : w+1 ≤ (W.env 0).width) :
    ∃ y, ExactRun W scanText s y (scanTicks u) minWrites ∧
      Holding out f 0 (leader f hu u) y := by
  obtain ⟨x, init, start⟩ := begin_scan hu high finish h fit width
  have room : ctl < W.hi := by change 256 < W.hi; omega
  obtain ⟨y, loop, done, _⟩ := ExactRun.countdown (r := 34) (b := scanBody)
    (I := fun k => Holding out f k (leader f hu (u-k))) (E := minWrites) (ticks := 9)
    room (by decide) (show u-1 ≤ W.hi by omega) (fun _ _ inv => inv.count)
    (fun _ _ inv => inv.control high)
    (fun _ _ hk inv => scan_step hu high finish fit width hk inv) start
  exact ⟨y, init.seq loop, done⟩

#print axioms scan_exact
#print axioms begin_scan
#print axioms probe
#print axioms gate_exact

end CVPRelease.ShortestRAM
