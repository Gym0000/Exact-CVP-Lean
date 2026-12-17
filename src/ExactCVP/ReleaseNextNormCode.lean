import ExactCVP.ReleaseWindowStep
import ExactCVP.ReleaseSpineBits
import ExactCVP.ReleaseWarmTargets

/-!
# A guarded scalar call after the physical window selection

The branch tests the stop flag itself. On fall-through the flag supplies
a known zero for the four copies. The Euclidean loop belongs to the
library's fixed normalization text. No bound or loop count is a RAM input.
-/

namespace CVPRelease.NextNorm

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction pivots)
open WindowStep (cut Input Room window allowance)
open WarmTargets (PairAt)
open ExpLoop (Exact)
open FasterSVP.GDD26.Lib.Binary (gcdIterations gcdIterations_le_size)

/-- The stop flag is zero on the only path that executes these copies. -/
def takeOps : Ops := [.add r[20] r[56] r[55], .add r[21] r[57] r[55]]
def putOps : Ops := [.add r[56] r[20] r[55], .add r[57] r[21] r[55]]

def reducePair : Text := .seq (block takeOps) (.seq Scalar.normCore (block putOps))
def guardPair : Text := .ifPos r[55] .skip reducePair
def text : Text := .seq WindowStep.text guardPair
def program (pc : ℕ) : Program := fragment ctl (lowered text) pc

/-- Exact write allowance on the positive-input scalar path, including
the two output words and the compiler's transfer register. -/
def scratch : Finset ℕ := {20,21,30,33,36,37,40,56,57,256}

/-- The enclosing call needs no additional writable locations. -/
def writes : Finset ℕ := WindowStep.writes

theorem scratch_sub : scratch ⊆ writes := by
  simp [Finset.insert_subset_iff, scratch, writes, WindowStep.mem_writes]

theorem mem_writes {r : ℕ} : r ∈ writes ↔
    (20 ≤ r ∧ r ≤ 28) ∨ (30 ≤ r ∧ r ≤ 37) ∨ (40 ≤ r ∧ r ≤ 66) ∨
    (200 ≤ r ∧ r ≤ 204) ∨ (206 ≤ r ∧ r ≤ 209) ∨ (214 ≤ r ∧ r ≤ 216) ∨ r = 256 :=
  WindowStep.mem_writes

theorem scratch_card : scratch.card = 10 := by decide
theorem writes_card : writes.card = 57 := by
  have eq : writes = (PickLoop.writes ∪ WindowStep.setupWrites) ∪ Finset.Icc 55 66 := by
    ext i
    simp only [mem_writes, Finset.mem_union, PickLoop.mem_writes, WindowStep.setupWrites,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    omega
  have sep : Disjoint PickLoop.writes WindowStep.setupWrites := by
    simp only [Finset.disjoint_left, PickLoop.mem_writes, WindowStep.setupWrites,
      Finset.mem_insert, Finset.mem_singleton]
    omega
  have endSep : Disjoint (PickLoop.writes ∪ WindowStep.setupWrites) (Finset.Icc 55 66) := by
    simp only [Finset.disjoint_left, Finset.mem_union, PickLoop.mem_writes, WindowStep.setupWrites,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    omega
  rw [eq, Finset.card_union_of_disjoint endSep, Finset.card_union_of_disjoint sep,
    PickLoop.card_writes, show WindowStep.setupWrites.card = 10 by decide, Nat.card_Icc]

theorem core_size : (lowered Scalar.normCore).size = 30 := rfl
theorem guard_size : (lowered guardPair).size = 37 := rfl
theorem text_size : (lowered text).size = 191 := rfl

theorem image (pc : ℕ) : program pc =
    WindowStep.program pc ++ fragment ctl (lowered guardPair) (pc+154) := by
  change fragment ctl (.seq (lowered WindowStep.text) (lowered guardPair)) pc = _
  rw [LinftySVP.Algorithm.Structured.fragment_seq, WindowStep.text_size]
  rfl

theorem program_length (pc : ℕ) : (program pc).length = 191 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, text_size]

theorem text_checked : VarianceRAM.checked (CenterRAM.image text) = true := by
  change VarianceRAM.checked (program 0) = true
  rw [image]
  exact WindowStep.checked_concat WindowStep.text_checked rfl

theorem text_clean : coinFree (lowered text) = true := rfl

/-- Placement allows unrelated code on either side. -/
def host (before after : Program) := before ++ (program before.length ++ after)

theorem host_at (before after : Program) :
    At (host before after) before.length (program before.length) := by
  have h := (At.self (before ++ (program before.length ++ after))).right.left
  rw [Nat.zero_add] at h
  exact h

/-- Positive orientation takes one jump, seeding takes seven steps,
and the loop has a three-step exit followed by two exact divisions. -/
def coreFuel (x d : ℤ) := 1 + (7 + (6*gcdIterations x.natAbs d.natAbs + 3 + 2))

def armFuel (x d : ℤ) := 1 + (2 + (coreFuel x d + 2)) + 2

theorem armFuel_eq (x d : ℤ) :
    armFuel x d = 20 + 6*gcdIterations x.natAbs d.natAbs := by
  unfold armFuel coreFuel
  omega

theorem armFuel_le {x d : ℤ} {b : ℕ} (hd : bits d ≤ b) :
    armFuel x d ≤ 20 + 12*b := by
  rw [armFuel_eq]
  have := gcdIterations_le_size x.natAbs d.natAbs
  change d.natAbs.size ≤ b at hd
  omega

#print axioms takeOps
#print axioms putOps
#print axioms Scalar.normCore
#print axioms reducePair
#print axioms guardPair
#print axioms text
#print axioms program
#print axioms writes
#print axioms scratch
#print axioms image
#print axioms text_checked
#print axioms armFuel
#print axioms armFuel_le

end CVPRelease.NextNorm
