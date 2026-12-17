import ExactCVP.ReleaseRectKeepSave

/-!
# Recovering the two pointers and exporting the search decision

No proposition on the old values of 20, 126 or 210–214 occurs in the
precondition. In particular, the first load consumes the constant 264.
-/
namespace CVPRelease.RectKeep

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RectSetup (Bank Raw Space Ports Payload rowWidth coeffWidth)
open RecoverRows (Answer)
open CVPRelease.Flow
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → writeAddr

variable {F : ℕ} {W : Window} {m u : Memory}

/-- The signed difference computed by the fourth instruction is exactly F. -/
theorem recover_checked (hi : 265 ≤ F) (room : F+66 ≤ W.hi)
    (header : m 264 = ((F+66 : ℕ) : ℤ)) :
    ∃ u, Spill.Checked W recover m u {20,126,214} ∧
      u 214 = ((F+66 : ℕ) : ℤ) ∧ u 126 = (F : ℤ) := by
  have small : 9 ≤ (W.env 0).width := address_word (i := 265) (by omega)
  have small' : 7 ≤ (W.env 0).width := by omega
  have wa : bits ((F : ℤ)+66) ≤ (W.env 0).width := by
    simpa using (show bits ((F+66 : ℕ) : ℤ) ≤ (W.env 0).width from address_word room)
  have safe : safeBlock W recover m := by
    simp [recover, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, header, wa]
    repeat' apply And.intro
    all_goals first | exact small | exact small' | omega
  have wr : writesIn {20,126,214} recover m := by
    simp [recover, writesIn, Named.Op.lower, writeAddr]
  refine ⟨_, ⟨safe, wr, rfl⟩, ?_, ?_⟩ <;>
    simp [recover, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, header]

structure ReportFits (W : Window) (m : Memory) : Prop where
  flag : bits (m 141) ≤ (W.env 0).width
  x : bits (m 142) ≤ (W.env 0).width
  y : bits (m 143) ≤ (W.env 0).width
  z : bits (m 144) ≤ (W.env 0).width

structure Reported (m u : Memory) : Prop where
  flag : u 210 = m 141
  x : u 211 = m 142
  y : u 212 = m 143
  z : u 213 = m 144

theorem report_checked (hi : 265 ≤ W.hi) (r : ReportFits W m) :
    ∃ u, Spill.Checked W report m u {20,210,211,212,213} ∧ Reported m u := by
  have safe : safeBlock W report m := by
    simp [report, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, r.flag, r.x, r.y, r.z]
    omega
  have wr : writesIn {20,210,211,212,213} report m := by
    simp [report, writesIn, Named.Op.lower, writeAddr]
  refine ⟨_, ⟨safe, wr, rfl⟩, ?_⟩
  constructor <;> simp [report, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply]

theorem recover_report (hi : 265 ≤ F) (room : F+66 ≤ W.hi)
    (header : m 264 = ((F+66 : ℕ) : ℤ)) (r : ReportFits W m) :
    ∃ u, Spill.Checked W (recover ++ report) m u ({20,126} ∪ rg 210 5) ∧
      u 214 = ((F+66 : ℕ) : ℤ) ∧ u 126 = (F : ℤ) ∧ Reported m u := by
  obtain ⟨v, first, base, loc⟩ := recover_checked hi room header
  have fit : ReportFits W v := by
    cases r
    constructor <;> rwa [first.frame _ (by decide)]
  obtain ⟨u, second, out⟩ := report_checked (by omega) fit
  refine ⟨u, (first.enlarge (by decide)).append (second.enlarge (by decide)),
    (second.frame _ (by decide)).trans base, (second.frame _ (by decide)).trans loc, ?_⟩
  exact ⟨out.flag.trans (first.frame _ (by decide)), out.x.trans (first.frame _ (by decide)),
    out.y.trans (first.frame _ (by decide)), out.z.trans (first.frame _ (by decide))⟩

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
  {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}

variable {y : Exit (Answer a b c n)}

/-- The input regions themselves bound the two ID indices. The z index
is charged by its own true count, also at rank and stride zero. -/
theorem report_fits (space : Space p n a b c d q)
    (result : RectSetup.Result Z (shifted p) C D R h t y) (w : ℕ) :
    ReportFits (window p.free c w) y.state.mem := by
  have aBound := space.mid.bound
  have bBound := space.diff.bound
  have x := y.value.1.1.isLt
  have y' := y.value.1.2.1.isLt
  have z := y.value.1.2.2.isLt
  have bound (i : ℕ) (le : i ≤ max (p.free+66) c) :
      bits (i : ℤ) ≤ ((window p.free c w).env 0).width := address_word le
  constructor
  · rcases result.flag with ⟨off,_⟩ | ⟨on,_⟩
    · rw [off]
      exact Nat.zero_le _
    · rw [on]
      exact bound 1 (by omega)
  · rw [result.selected.x]
    exact bound _ (by omega)
  · rw [result.selected.y]
    exact bound _ (by omega)
  · rw [result.selected.z]
    exact bound _ (by omega)

#print axioms recover_checked
#print axioms recover_report
#print axioms report_fits

end CVPRelease.RectKeep

