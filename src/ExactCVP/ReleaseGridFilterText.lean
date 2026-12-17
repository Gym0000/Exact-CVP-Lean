import ExactCVP.ReleaseGridFilterModel

/-! # The fixed returning filter and its running time -/

namespace CVPRelease.GridFilter

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized)
open Spec (Basis)
open LevelReuse (Cache)
open Grid (Width)
open GridRAM (pack PairAt pairValue)
open ExpLoop (Exact)
open CVPBase (gsLengthSq)

variable {m n a p b d k j r : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {q : Width} {qs : List Width} {u v : Memory}
  {C : Cache n} {W : Window} {s z : State} {P : Program}

/-- Register 119 saves the old frontier. Registers 112 and 113 walk the
input, 114 and 115 track the output, 116 holds one and 117 holds 16d. -/
def initOps : Ops :=
  [.const r[211] 0, .const r[116] 1, .add r[112] r[110] r[211],
   .add r[113] r[111] r[211], .add r[114] r[212] r[211], .add r[119] r[212] r[211],
   .const r[115] 0, .const r[117] 16, .mul r[117] r[117] r[120]]

/-- Each indirect operand is consumed immediately, including the two
store sources below. This also certifies their widths on the host. -/
def fetchOps : Ops :=
  [.load r[212] r[112], .add r[212] r[212] r[211], .add r[112] r[112] r[116],
   .load r[213] r[112], .add r[213] r[213] r[211], .add r[112] r[112] r[116],
   .sub r[113] r[113] r[116]]

def emitOps : Ops :=
  [.store r[114] r[212], .add r[212] r[212] r[211], .add r[114] r[114] r[116],
   .store r[114] r[213], .add r[213] r[213] r[211], .add r[114] r[114] r[116],
   .add r[115] r[115] r[116]]

/-- The jump skips both stores exactly when the cut is too small. -/
def select : Text :=
  .seq (.atom (.sub r[118] r[117] r[51])) (.ifPos r[118] .skip (block emitOps))

def visit : Text := .seq (block fetchOps) (.seq WindowStep.search select)
def scan : Text := .whilePos r[113] visit
def finishOps : Ops := [.add r[212] r[114] r[211]]
def text : Text := .seq (block initOps) (.seq scan (block finishOps))
def program (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem text_size : (lowered text).size = 158 := rfl
theorem program_length (pc : ℕ) : (program pc).length = 158 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length, text_size]

theorem checked : VarianceRAM.checked (CenterRAM.image text) = true := by
  change VarianceRAM.checked (program 0) = true
  rfl

def scratch := WindowStep.searchWrites ∪ {112,113,114,115,116,117,118,211,212,213}

def changes (b k : ℕ) := scratch ∪ rg b (2*k)
def writes (b k : ℕ) := insert 119 (changes b k)

theorem mem_scratch : r ∈ scratch ↔ r ∈ WindowStep.searchWrites ∨
    112 ≤ r ∧ r ≤ 118 ∨ 211 ≤ r ∧ r ≤ 213 := by
  simp only [scratch, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  apply or_congr_right
  omega

theorem scratch_bound (hr : r ∈ scratch) :
    r ≤ 256 ∧ r ≠ 105 ∧ r ≠ 110 ∧ r ≠ 111 ∧ r ≠ 119 ∧ r ≠ 120 ∧ r ≠ 205 ∧ r ≠ 210 ∧
    (r < 220 ∨ r > 255) := by
  rw [mem_scratch] at hr
  rcases hr with he | he
  · have := WindowStep.mem_writes.mp (WindowStep.search_sub he)
    omega
  · omega

theorem mem_changes : r ∈ changes b k ↔ r ∈ scratch ∨ b ≤ r ∧ r < b+2*k := by
  rw [changes, Finset.mem_union, mem_rg]

theorem ctrl (b k : ℕ) : ctl ∈ changes b k := by
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  exact WindowStep.loop_sub (by simp [PickLoop.mem_writes, show ctl = 256 by rfl])

theorem scratch_sub (b k : ℕ) : scratch ⊆ changes b k := Finset.subset_union_left

theorem mem_writes : r ∈ writes b k ↔ r = 119 ∨ r ∈ scratch ∨ b ≤ r ∧ r < b+2*k := by
  rw [writes, Finset.mem_insert, mem_changes]

/-- Exact clocks depend only on the mathematical input. -/
def searchSteps (A : Basis m n) (q : Width) :=
  15 + PickLoop.fuel (Pick.suffixData (gsLengthSq A) 0) (GridSolve.decode q) n

def selectSteps (A : Basis m n) (d : ℕ) (q : Width) :=
  1 + if keep A d q then 10 else 1

def visitSteps (A : Basis m n) (d : ℕ) (q : Width) :=
  7 + (searchSteps A q + selectSteps A d q)

def elapsed (A : Basis m n) (d : ℕ) : List Width → ℕ
  | [] => 0
  | q :: qs => 1 + visitSteps A d q + 2 + elapsed A d qs

def fuel (A : Basis m n) (d : ℕ) (qs : List Width) := 9 + (elapsed A d qs + 3 + 1)

def each (n : ℕ) := 36 + PickLoop.stepBound n (ScalarBounds.bits n)
def ticks (n k : ℕ) := 13 + k * each n

theorem elapsed_le (A : Basis m n) (d : ℕ) (qs : List Width) :
    elapsed A d qs ≤ qs.length * each n := by
  induction qs with
  | nil => simp [elapsed]
  | cons q qs ih =>
    have bound := (PickLoop.fuel_le (Pick.suffixData (gsLengthSq A) 0)
      (GridSolve.decode q) n).trans (PickLoop.ticks_le ..)
    rw [elapsed, List.length_cons, Nat.succ_mul]
    unfold visitSteps searchSteps selectSteps
    unfold each at *
    simp only [Nat.sub_zero] at bound
    split <;> omega

theorem fuel_le (A : Basis m n) (d : ℕ) (qs : List Width) :
    fuel A d qs ≤ ticks n qs.length := by
  have := elapsed_le A d qs
  unfold fuel ticks
  omega

#print axioms text
#print axioms program
#print axioms checked
#print axioms fuel
#print axioms fuel_le

end CVPRelease.GridFilter
