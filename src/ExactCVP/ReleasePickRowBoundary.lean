import ExactCVP.ReleasePickRowExample

/-! End-to-end boundary tests for the prefix on an actual integer series table. -/

namespace CVPRelease.PickRow

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace Boundary

def timeout : ℕ → Bool := fun _ => true
def early : ℕ → Bool := fun _ => false
def later : ℕ → Bool := fun i => decide (i ≤ 8)

def bases := packed 3 1 3

/-- Clock, row number, exhaustion, the two copied words and all indirect addresses. -/
def report {len : ℕ} (x : Batch 3 1 1 len) :=
  (x.ticks,x.index.val,x.failure.toNat,x.selected ⟨0,by decide⟩,x.selected ⟨1,by decide⟩,
    (x.reads bases).map Prod.fst)

theorem timeout_report : report (test timeout).batch =
    (426,0,1,-3,1,[273] ++ List.range' 280 24 ++ [275,274]) := by
  rw [batch_eq]
  decide

theorem early_report : report (test early).batch =
    (282,0,0,-3,1,[273] ++ List.range' 280 8 ++ [272,271,275,274]) := by
  rw [batch_eq]
  decide

theorem later_report : report (test later).batch =
    (372,2,0,3,-1,[273] ++ List.range' 280 16 ++ [272,273,279,278]) := by
  rw [batch_eq]
  decide

/-- This relates literal expectations to the returning machine path. The
old value of 253 is arbitrary. The untouched prefix is at address 258. -/
def Check (dirty : Memory) (f : ℕ → Bool) (steps row flag : ℕ) (l r : ℤ) (log : List ℕ) : Prop :=
  ∃ m u reads, Input (test f) bases m ∧ m 253 = dirty 253 ∧
    m 259 = dirty 259 ∧ m 260 = dirty 260 ∧
    Ticket.Path ((test f).prefixWindow bases 2) (writes 258 3 1) pickAndCopy m u steps reads ∧
    reads.map Prod.fst = log ∧ Handoff (test f) bases u ∧
    u 204 = 192 ∧ u 215 = (row : ℤ) ∧ u 216 = (flag : ℤ) ∧ u 253 = 304 ∧
    u 258 = dirty 258 ∧ u 259 = l ∧ u 260 = r ∧ ∀ j, 261 ≤ j → u j = m j

theorem check (dirty : Memory) {f : ℕ → Bool} {steps row flag : ℕ} {l r : ℤ} {log : List ℕ}
    (eq : report (test f).batch = (steps,row,flag,l,r,log)) :
    Check dirty f steps row flag l r log := by
  simp only [report, Prod.mk.injEq] at eq
  obtain ⟨clock,idx,status,left,right,loads⟩ := eq
  obtain ⟨m,h,old,vec,_⟩ := packed_input (test f) dirty
  obtain ⟨u,path,out⟩ := handoff_path (packed_separate (test f)) (valid f) (small f) le_rfl h
  have fr : SameOutside (writes 258 3 1) m u := path.frame
  have id : u 215 = (row : ℤ) := out.index.trans (congrArg Nat.cast idx)
  have bit : u 216 = (flag : ℤ) := out.flag.trans (congrArg Nat.cast status)
  have saved : u 204 = (Suffix.total (test f).tab : ℤ) := out.saved
  rw [total_eq] at saved
  have ptr : u 253 = ((280+(test f).batch.first : ℕ) : ℤ) := out.cursor
  rw [first_eq] at ptr
  have words := CenterRAM.coord_fields.mp out.suffix
  subst steps
  exact ⟨m,u,_,h,old 253 (show 253 < 261 by decide) (by decide),vec 1,vec 2,path,loads,out,
    saved,id,bit,ptr,(fr 258 (by simp)).trans (vec 0),
    (words ⟨0,by decide⟩).trans left,(words ⟨1,by decide⟩).trans right,
    fun j hj => kept fr (by omega) (by omega)⟩

/-- The same first record returns with opposite status bits. The all-ones
input exhausts its three blocks and performs no search probes. -/
theorem zero_and_exhaustion (dirty : Memory) :
    Check dirty early 282 0 0 (-3) 1 ([273] ++ List.range' 280 8 ++ [272,271,275,274]) ∧
    Check dirty timeout 426 0 1 (-3) 1 ([273] ++ List.range' 280 24 ++ [275,274]) :=
  ⟨check dirty early_report,check dirty timeout_report⟩

/-- Reject 255, then accept 128 at the inclusive boundary of row one.
The resulting row is two and its last word is negative. -/
theorem last_row (dirty : Memory) :
    Check dirty later 372 2 0 3 (-1) ([273] ++ List.range' 280 16 ++ [272,273,279,278]) :=
  check dirty later_report

end Boundary
end CVPRelease.PickRow
