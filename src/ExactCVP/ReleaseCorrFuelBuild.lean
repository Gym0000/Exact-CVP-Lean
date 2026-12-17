import ExactCVP.ReleaseCorrFuelGrid

/-! # Optional generation in the first free high interval

The full entry accepts a pointer in 134 to the first free word. Only the
output array may change in high memory. Its old contents are unrestricted.
-/

namespace CVPRelease.CorrFuel

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add Instr)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open GridRAM (Regular wordBound)
open Grid (entryBits)
open DenomRAM (addrLen)

variable {m n p a g w i d e k : ℕ} {A : Basis m n} {s u : Memory}
  {P : Program} {v z : State} {W : Window}

/-- Install the four grid descriptors from the original ABI. -/
def setupOps : Ops :=
  [.const r[22] 0, .add r[210] r[120] r[22], .add r[213] r[121] r[22],
   .add r[212] r[134] r[22], .const r[22] 2, .add r[211] r[130] r[22]]

def setupWrites : Finset ℕ := {22,210,211,212,213}
def buildText : Text := .seq (block setupOps) GridRAM.text
def buildTicks (m n g : ℕ) := 6 + GridRAM.ticks m n g
def buildWrites (m n g a : ℕ) := setupWrites ∪ GridRAM.writes a (GridRAM.count m n g)

def fullText : Text := .seq buildText selectText
def fullCode (pc : ℕ) := GridRAM.image fullText pc
def fullWrites (m n g a : ℕ) := buildWrites m n g a ∪ writes
def fullTicks (m n g e : ℕ) := buildTicks m n g + selectTicks m n g e
def fullTime (m n w e r t c : ℕ) :=
  charge (gridWidth m n w e) (gridAddr m n w r t c 207) (fullTicks m n w e)

theorem build_size : (lowered buildText).size = 102 := rfl
theorem full_size : (lowered fullText).size = 207 := rfl
theorem full_clean : RSA.Machine.Primitives.coinFree (lowered fullText) = true :=
  coinFree_seq (coinFree_seq (a := block setupOps) rfl GridRAM.clean) select_clean

theorem build_regular : Regular buildText :=
  Regular.seq (t := block setupOps) ⟨fun _ => rfl, rfl⟩ GridRAM.regular

theorem full_regular : Regular fullText := build_regular.seq select_regular

theorem fullTicks_mono (h : g ≤ w) : fullTicks m n g e ≤ fullTicks m n w e :=
  Nat.add_le_add (Nat.add_le_add_left (GridRAM.ticks_mono h) 6) (selectTicks_mono h)

theorem mem_build {j : ℕ} : j ∈ buildWrites m n g a ↔
    (20 ≤ j ∧ j ≤ 37) ∨ (210 ≤ j ∧ j ≤ 213) ∨ j = 256 ∨
    (a ≤ j ∧ j < a+2*GridRAM.count m n g) := by
  simp only [buildWrites, setupWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, GridRAM.mem_writes]
  omega

theorem mem_full {j : ℕ} : j ∈ fullWrites m n g a ↔
    (20 ≤ j ∧ j ≤ 40) ∨ j = 126 ∨ (210 ≤ j ∧ j ≤ 213) ∨ (220 ≤ j ∧ j ≤ 225) ∨
    j = 256 ∨ (a ≤ j ∧ j < a + 2*GridRAM.count m n g) := by
  rw [fullWrites, Finset.mem_union, mem_build, mem_writes]
  omega

theorem setup_run (src : 257 < p) (top : p+2 ≤ W.hi) (dest : a ≤ W.hi)
    (fit : m+n ≤ (W.env 0).width) (args : Header m n p s) (free : s 134 = (a:ℤ)) :
    Runs W (block setupOps) s 6 setupWrites (GridRAM.Args m n (p+2) a) := by
  have wm : addressBits m ≤ (W.env 0).width := (Setup.size_self m).trans (by omega)
  have wn : addressBits n ≤ (W.env 0).width := (Setup.size_self n).trans (by omega)
  have wp : addressBits p ≤ (W.env 0).width := address_word (by omega)
  have wa : addressBits a ≤ (W.env 0).width := address_word dest
  have two : bits (2:ℤ) ≤ (W.env 0).width := address_word (i := 2) (by omega)
  refine Runs.block setupOps ?_ ?_ ?_
  · simp [setupOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, args.rows, args.cols, args.base, free,
      wm, wn, wp, wa, two, show bits (0:ℤ) = 0 from rfl]
    omega
  · simp [setupOps, writesIn, Named.Op.lower, writeAddress, setupWrites]
  · constructor <;> simp [setupOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      args.rows, args.cols, args.base, free]

structure Built (A : Basis m n) (p a d i : ℕ) (u : Memory) : Prop where
  args : SelectArgs m n p d i u
  data : WordsAt u p (Spec.basisFields A)
  grid : GridRAM.Result A (p+2) a u

theorem build_run (src : 257 < p) (after : p+2+2*(m*n) ≤ a) (free : s 134 = (a:ℤ))
    (args : SelectArgs m n p d i s) (data : WordsAt s p (Spec.basisFields A)) :
    Runs (gridWindow m n (entryBits A) p a d.size) buildText s (buildTicks m n (entryBits A))
      (buildWrites m n (entryBits A) a) (Built A p a d i) := by
  let W := gridWindow m n (entryBits A) p a d.size
  have limit : a + 2*GridRAM.count m n (entryBits A) ≤ W.hi := le_max_right ..
  have dest : a ≤ W.hi := (Nat.le_add_right ..).trans limit
  have fit : m+n ≤ (W.env 0).width := by
    have h : W.width ≤ (W.env 0).width := by simp [Window.env]; omega
    apply le_trans _ h
    change m+n ≤ width m n (entryBits A) d.size (wordBound m n (entryBits A))
    unfold width
    omega
  have lay : GridRAM.Layout W m n (entryBits A) (p+2) a :=
    ⟨by omega,by omega,by omega,limit,apart_disjoint (.inl after),
     by change _ ≤ width m n (entryBits A) d.size (wordBound m n (entryBits A))
        unfold width
        omega⟩
  have call : Runs W buildText s (buildTicks m n (entryBits A))
      (buildWrites m n (entryBits A) a) (GridRAM.Result A (p+2) a) := by
    refine (setup_run src (by omega) dest fit args.toHeader free).seq ?_
    intro v fr desc
    apply GridRAM.kernel_run lay desc
    intro j
    exact (fr _ (by simp only [setupWrites,Finset.mem_insert,Finset.mem_singleton]; omega)).trans
      ((GridRAM.basis_words.mp data).2.2 j)
  apply call.result
  intro u fr grid
  have head : Header m n p u :=
    ⟨(fr 120 (by rw [mem_build]; omega)).trans args.rows,
     (fr 121 (by rw [mem_build]; omega)).trans args.cols,
     (fr 130 (by rw [mem_build]; omega)).trans args.base⟩
  refine ⟨⟨head,(fr 131 (by rw [mem_build]; omega)).trans args.depth,
    (fr 135 (by rw [mem_build]; omega)).trans args.index⟩,?_,grid⟩
  obtain ⟨rows,cols,_⟩ := GridRAM.basis_words.mp data
  exact GridRAM.basis_words.mpr ⟨(fr p (by rw [mem_build]; omega)).trans rows,
    (fr (p+1) (by rw [mem_build]; omega)).trans cols,grid.input⟩

#print axioms buildText
#print axioms fullText
#print axioms fullCode
#print axioms fullTicks
#print axioms fullTime
#print axioms build_run

end CVPRelease.CorrFuel
