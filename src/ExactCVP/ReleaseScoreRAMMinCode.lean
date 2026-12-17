import ExactCVP.ReleaseScoreRAMOrder
import RSA.RAM.Lib.Build.Trace

/-!
# Deterministic first minimum

Initialize from the first physical output cell. Only a strict improvement
replaces the incumbent. The taken branch copies two words. The other
branch skips and takes the two-instruction transfer, for equal cost in ticks.
-/

namespace CVPRelease.ScoreRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog loopLog_length)

open RSA.Machine.Primitives

def minInit : Ops :=
  [.const ⟨32, by decide⟩ 1,
   .const ⟨33, by decide⟩ 0,
   .load ⟨220, by decide⟩ ⟨216, by decide⟩,
   .sub ⟨34, by decide⟩ ⟨215, by decide⟩ ⟨32, by decide⟩]

def compareOps : Ops :=
  [.sub ⟨35, by decide⟩ ⟨215, by decide⟩ ⟨34, by decide⟩,
   .add ⟨36, by decide⟩ ⟨216, by decide⟩ ⟨35, by decide⟩,
   .load ⟨36, by decide⟩ ⟨36, by decide⟩,
   .sub ⟨37, by decide⟩ ⟨220, by decide⟩ ⟨36, by decide⟩,
   .sub ⟨34, by decide⟩ ⟨34, by decide⟩ ⟨32, by decide⟩]

def replaceOps : Ops :=
  [.mul ⟨33, by decide⟩ ⟨35, by decide⟩ ⟨32, by decide⟩,
   .mul ⟨220, by decide⟩ ⟨36, by decide⟩ ⟨32, by decide⟩]

def improve : Text := .ifPos ⟨37, by decide⟩ (block replaceOps) .skip

def minBody : Text := .seq (block compareOps) improve

def minText : Text := .seq (block minInit) (.whilePos ⟨34, by decide⟩ minBody)

/-- Full entry for a nonempty coefficient table. Register 33 gives the
earliest minimizing ID and 220 its score. The entire score array survives. -/
def selectText : Text := .seq tableText minText

def selectProgram (pc : ℕ) : Program := fragment ctl (lowered selectText) pc

theorem select_clean : coinFree (lowered selectText) = true := rfl
theorem select_size : (lowered selectText).size = 63 := rfl

def minTicks (u : ℕ) := 4 + ((u-1)*(8+3)+3)
def selectTicks (u m n : ℕ) := tableTicks u m n + minTicks u

theorem select_rate (u m n : ℕ) : selectTicks u m n ≤ 28*((u+1)*(m+1)*(n+1)) := by
  have upper : u+1 ≤ (u+1)*(m+1)*(n+1) :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos m)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
  have := (table_rate u m n).2
  unfold selectTicks minTicks
  omega

def minWrites : Finset ℕ := rg 32 6 ∪ {220,256}
def selectWrites (out u : ℕ) : Finset ℕ := tableWrites out u ∪ minWrites

theorem mem_minWrites {a : ℕ} :
    a ∈ minWrites ↔ (32 ≤ a ∧ a < 38) ∨ a = 220 ∨ a = 256 := by
  simp only [minWrites, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]

variable {u out k w : ℕ} {f : Fin u → ℤ} {W : Window} {s y : Memory}

/-- Ties in the processed prefix go to the smallest ID. -/
structure Best (f : Fin u → ℤ) (cut : ℕ) (i : Fin u) : Prop where
  seen : i.val < cut
  minimal : ∀ j : Fin u, j.val < cut → f i ≤ f j
  first : ∀ j : Fin u, j.val < cut → f i = f j → i.val ≤ j.val

theorem Best.start (hu : 0 < u) (f : Fin u → ℤ) : Best f 1 ⟨0,hu⟩ := by
  refine ⟨by simp, ?_, fun _ _ _ => Nat.zero_le _⟩
  intro j hj
  have eq : j = ⟨0,hu⟩ := Fin.ext (Nat.lt_one_iff.mp hj)
  rw [eq]

theorem Best.replace {i j : Fin u} (h : Best f j.val i) (better : f j < f i) :
    Best f (j.val+1) j := by
  refine ⟨by omega, ?_, ?_⟩
  · intro a ha
    by_cases eq : a = j
    · rw [eq]
    · exact better.le.trans (h.minimal a (by have : a.val ≠ j.val := mt Fin.ext eq; omega))
  · intro a ha eq
    by_contra! lt
    exact (better.trans_le (h.minimal a lt)).ne eq

theorem Best.retain {i j : Fin u} (h : Best f j.val i) (keep : f i ≤ f j) :
    Best f (j.val+1) i := by
  refine ⟨Nat.lt_succ_of_lt h.seen, ?_, ?_⟩
  · intro a ha
    by_cases eq : a = j
    · exact eq.symm ▸ keep
    · exact h.minimal a (by have : a.val ≠ j.val := mt Fin.ext eq; omega)
  · intro a ha eq
    by_cases lt : a.val < j.val
    · exact h.first a lt eq
    · exact h.seen.le.trans (by omega)

structure Resident (out : ℕ) (f : Fin u → ℤ) (s : Memory) : Prop where
  count : s 215 = (u : ℤ)
  base : s 216 = (out : ℤ)
  data : RowAt s out f

theorem Resident.keep (h : Resident out f s) (high : 258 ≤ out) (fr : SameOutside minWrites s y) :
    Resident out f y :=
  ⟨(fr 215 (by decide)).trans h.count, (fr 216 (by decide)).trans h.base,
    fun i => (fr _ (by rw [mem_minWrites]; omega)).trans (h.data i)⟩

structure Tracking (out : ℕ) (f : Fin u → ℤ) (k : ℕ) (s : Memory) : Prop where
  resident : Resident out f s
  one : s 32 = 1
  count : s 34 = (k : ℤ)
  winner : ∃ i, Best f (u-k) i ∧ s 33 = (i.val : ℤ) ∧ s 220 = f i

theorem Tracking.control (h : Tracking out f k s) (high : 258 ≤ out) :
    Tracking out f k (s.update ctl 1) := by
  obtain ⟨i, best, index, value⟩ := h.winner
  have ctrl : ctl ∈ minWrites := by decide
  have eq : ctl = 256 := rfl
  refine ⟨h.resident.keep high ((SameOutside.refl _ _).update ctrl 1), ?_, ?_, i, best, ?_, ?_⟩ <;>
    simp [eq, Finsupp.update_apply, h.one, h.count, index, value]

/-- Both outcomes of the strict comparison use three real instructions. -/
theorem improve_yes (room : ctl < W.hi) (on : 0 < s 37) (width : bits (s 37) ≤ (W.env 0).width)
    (take : ExactRun W (block replaceOps) s y 2 minWrites) :
    ExactRun W improve s y 3 minWrites := by
  have tr : Build.Trace W minWrites (block replaceOps) s y 2 :=
    ⟨take.steps, take.frame, take.writes⟩
  have yes := Build.Trace.ifPos (r := ⟨37, by decide⟩) (b := .skip) on room width tr
  exact ⟨yes.steps, yes.frame, yes.writes⟩

theorem improve_no (room : ctl < W.hi) (off : ¬ 0 < s 37)
    (width : bits (s 37) ≤ (W.env 0).width) :
    ExactRun W improve s (s.update ctl 1) 3 minWrites := by
  have no := Build.Trace.ifNonpos (r := ⟨37, by decide⟩) (a := block replaceOps) off room width
    (by decide : ctl ∈ minWrites) (Build.Trace.skip W minWrites s)
  exact ⟨no.steps, no.frame, no.writes⟩

#print axioms minText
#print axioms selectText
#print axioms selectProgram
#print axioms improve_no

end CVPRelease.ScoreRAM
