import ExactCVP.ReleaseDedupPayloadWidth

/-! # A physical running maximum for both signs of a loaded word -/

namespace CVPRelease.DedupPayload

open LinftySVP.Algorithm
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, run → execute,
  addressBits → addrBits, bits → bitCount
open Split (IntTable)
open DistinctRows (Bases chosen Materialized workspace)
open Edge (TableAt FitsTable)
open LinftySVP.Algorithm.Structured.Op renaming instruction → opInstruction, eval → evalOp,
  writeAddress → opWrite
open Edge (ExactRun)

variable {W : Window} {B : Bases} {src dst r m w k : ℕ} {s v z : Mem}
  {X : IntTable r m} {Y : IntTable r 2}

/-- Compare 26 against the current maximum in 20. The taken branch uses
two instructions, exactly matching the cost of the fall-through transfer. -/
def compareOps : Ops := [.sub r[27] r[26] r[20]]
def takeOps : Ops := [.const r[20] 1, .mul r[20] r[26] r[20]]
def takeText : Text := .ifPos r[27] (block takeOps) .skip
def maxText : Text := .seq (block compareOps) takeText

def negateOps : Ops := [.const r[27] 0, .sub r[26] r[27] r[26]]
def magnitudeText : Text := .seq maxText (.seq (block negateOps) maxText)

def maxWrites : Finset ℕ := {20, 27, 256}
def magnitudeWrites : Finset ℕ := {20, 26, 27, 256}

theorem take_exact {a x : ℤ} (room : 256 < W.hi)
    (word : bitCount (s 27) ≤ (W.env 0).width) (wx : bitCount x ≤ (W.env 0).width)
    (guard : s 27 = x-a) (old : s 20 = a) (val : s 26 = x) :
    ∃ z, ExactRun W takeText s z 3 maxWrites ∧ z 20 = max a x := by
  by_cases h : 0 < s 27
  · have one : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
    have safe : safeBlock W takeOps s := by
      simp [takeOps, safeBlock, safeOp, Named.Op.lower, opInstruction, evalOp,
        operands, memoryAddresses, Finsupp.update_apply, one, val, wx]
      omega
    have wr : writesIn maxWrites takeOps s := by
      simp [takeOps, writesIn, Named.Op.lower, opWrite, maxWrites]
    have run := ExactRun.ofBlock takeOps safe wr
    have tr : Build.Trace W maxWrites (block takeOps) s (evalBlock takeOps s) 2 :=
      ⟨run.steps, run.frame, run.writes⟩
    have yes := Build.Trace.ifPos (r := ⟨27, by decide⟩) (b := .skip) h room word tr
    refine ⟨_, ⟨yes.steps, yes.frame, yes.writes⟩, ?_⟩
    simp [takeOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, val,
      max_eq_right (show a ≤ x by omega)]
  · have no := Build.Trace.ifNonpos (r := ⟨27, by decide⟩) (a := block takeOps) h room word
      (by decide : ctl ∈ maxWrites) (Build.Trace.skip W maxWrites s)
    refine ⟨_, ⟨no.steps, no.frame, no.writes⟩, ?_⟩
    simp [Finsupp.update_apply, show ctl = 256 from rfl, old, max_eq_left (show x ≤ a by omega)]

theorem max_exact {a x : ℤ} (room : 256 < W.hi) (space : w+1 ≤ (W.env 0).width)
    (wa : bitCount a ≤ w) (wx : bitCount x ≤ w) (old : s 20 = a) (val : s 26 = x) :
    ∃ z, ExactRun W maxText s z 4 maxWrites ∧ z 20 = max a x := by
  have aFit : bitCount a ≤ (W.env 0).width := by omega
  have xFit : bitCount x ≤ (W.env 0).width := by omega
  have safe : safeBlock W compareOps s := by
    simp [compareOps, safeBlock, safeOp, Named.Op.lower, opInstruction,
      operands, memoryAddresses, old, val, aFit, xFit]
    omega
  have wr : writesIn maxWrites compareOps s := by
    simp [compareOps, writesIn, Named.Op.lower, opWrite, maxWrites]
  have step := ExactRun.ofBlock compareOps safe wr
  have diff : evalBlock compareOps s 27 = x-a := by
    simp [compareOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, old, val]
  have word : bitCount (evalBlock compareOps s 27) ≤ (W.env 0).width := by
    rw [diff]
    exact (LinftySVP.Algorithm.bits_sub_bound x a wx wa).trans space
  obtain ⟨z, path, done⟩ := take_exact room word xFit diff
    (by simp [compareOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, old])
    ((step.frame _ (by decide)).trans val)
  exact ⟨z, step.seq path, done⟩

theorem negate_exact {x : ℤ} (room : 256 < W.hi)
    (fit : bitCount x ≤ (W.env 0).width) (val : s 26 = x) :
    ∃ z, ExactRun W (block negateOps) s z 2 {26, 27} ∧ z 26 = -x := by
  have zero : bitCount 0 ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W negateOps s := by
    simp [negateOps, safeBlock, safeOp, Named.Op.lower, opInstruction, evalOp,
      operands, memoryAddresses, Finsupp.update_apply, val, fit, zero]
    omega
  have wr : writesIn {26, 27} negateOps s := by
    simp [negateOps, writesIn, Named.Op.lower, opWrite]
  refine ⟨_, ExactRun.ofBlock negateOps safe wr, ?_⟩
  simp [negateOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, val]

/-- The only possibly wider operand is a comparison difference. No
squaring, externally supplied sign bit or maximum primitive is used. -/
theorem magnitude_exact {a : ℕ} {x : ℤ} (room : 256 < W.hi)
    (space : w+1 ≤ (W.env 0).width) (wa : a.size ≤ w) (wx : bitCount x ≤ w)
    (old : s 20 = (a : ℤ)) (val : s 26 = x) :
    ∃ z, ExactRun W magnitudeText s z 10 magnitudeWrites ∧
      z 20 = ((max a x.natAbs : ℕ) : ℤ) := by
  obtain ⟨v, first, high⟩ := max_exact room space (a := (a : ℤ)) wa wx old val
  obtain ⟨y, neg, low⟩ := negate_exact room (wx.trans (by omega))
    ((first.frame _ (by decide)).trans val)
  have wide : bitCount (max (a : ℤ) x) ≤ w := by
    rcases le_total (a : ℤ) x with h | h
    · rw [max_eq_right h]; exact wx
    · rw [max_eq_left h]; exact wa
  have opposite : bitCount (-x) ≤ w := by
    simpa only [LinftySVP.Algorithm.bits, FasterSVP.RAM.bits, Int.natAbs_neg] using wx
  obtain ⟨z, last, out⟩ := max_exact room space wide opposite
    ((neg.frame _ (by decide)).trans high) low
  have inc : maxWrites ⊆ magnitudeWrites := by decide
  have small : ({26, 27} : Finset ℕ) ⊆ magnitudeWrites := by decide
  exact ⟨z, (first.enlarge inc).seq ((neg.enlarge small).seq (last.enlarge inc)), by omega⟩

#print axioms compareOps
#print axioms takeOps
#print axioms takeText
#print axioms negateOps
#print axioms take_exact
#print axioms negate_exact
#print axioms maxText
#print axioms magnitudeText
#print axioms max_exact
#print axioms magnitude_exact

end CVPRelease.DedupPayload
