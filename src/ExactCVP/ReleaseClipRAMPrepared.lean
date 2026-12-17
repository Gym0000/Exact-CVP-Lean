import ExactCVP.ReleaseClipRAMCost

/-!
# Reuse a resident denominator and cleared matrix

The public denominator program returns its product in 220. Copy it
to 217 before scoring and restore it on exit. The separate target
workspace protects the cleared original target, even when it is nonzero.
-/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

open Chunks (blockLog indirect)
open Edge (Observed Log loopLog)
open ScoreRAM (Traced)

variable {W : Window} {s y : Memory} {p q r m n u w : ℕ} {e : ℤ}
  {A : Spec.Basis m n} {X : IntTable m n} {z : Spec.Coeff n}
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.Structured (At fragment SameOutside)

variable {P : Program} {x b : State} {H L : ℕ}
variable {t : Fin m → ℚ}

def saveOps : Ops :=
  [.const ⟨20, by decide⟩ 1,
   .mul ⟨217, by decide⟩ ⟨220, by decide⟩ ⟨20, by decide⟩]

def returnOps : Ops :=
  [.const ⟨20, by decide⟩ 1,
   .mul ⟨220, by decide⟩ ⟨217, by decide⟩ ⟨20, by decide⟩]

def preparedText : Text := .seq (block saveOps) (.seq clipText (block returnOps))

def preparedProgram (pc : ℕ) : Program := fragment ctl (lowered preparedText) pc

theorem prepared_size : (lowered preparedText).size = 77 := rfl
theorem prepared_clean : RSA.Machine.Primitives.coinFree (lowered preparedText) = true := rfl

def preparedWrites (q r m n : ℕ) := insert 217 (writes q r m n)

def preparedWidth (A : Spec.Basis m n) (t : Fin m → ℚ) (w : ℕ) :=
  max (Spec.cvpBits A t).length w

theorem prepared_bits (h : DenomRAM.Prepared A t p s) (w : ℕ) :
    FitsTable (preparedWidth A t w) (Twice.prepare A t t 0).matrix ∧
    bits (Twice.inputDen A t : ℤ) ≤ preparedWidth A t w := by
  constructor
  · intro i j
    rw [← h.matrix t 0 i j, Nat.add_assoc]
    have lt : i.val*n + j.val < m*n+m := (Edge.flat_bound i j).trans_le (Nat.le_add_right ..)
    exact (h.width.2 ⟨_,lt⟩).trans (le_max_left ..)
  · rw [← h.common]
    exact h.width.1.trans (le_max_left ..)

theorem save_exact (room : 256 < W.hi) (scale : s 220 = e) (word : bits e ≤ (W.env 0).width) :
    ∃ a, Traced W (block saveOps) s a 2 {20,217} [none,none] ∧ a 217 = e := by
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W saveOps s := by
    simp [saveOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, scale, word, one]
    omega
  have wr : writesIn {20,217} saveOps s := by
    simp [saveOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ⟨ExactRun.ofBlock _ safe wr, rfl, ?_⟩, ?_⟩
  · apply Observed.ops _ (by simp [saveOps, Named.Op.lower])
    simp [saveOps, blockLog, Named.Op.lower, instruction, indirect]
  simp [saveOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, scale]

theorem return_exact (room : 256 < W.hi) (scale : s 217 = e) (word : bits e ≤ (W.env 0).width) :
    ∃ a, Traced W (block returnOps) s a 2 {20,220} [none,none] ∧ a 220 = e := by
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W returnOps s := by
    simp [returnOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, scale, word, one]
    omega
  have wr : writesIn {20,220} returnOps s := by
    simp [returnOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ⟨ExactRun.ofBlock _ safe wr, rfl, ?_⟩, ?_⟩
  · apply Observed.ops _ (by simp [returnOps, Named.Op.lower])
    simp [returnOps, blockLog, Named.Op.lower, instruction, indirect]
  simp [returnOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, scale]

theorem prepared_keep (lay : Layout W p q r m n) (h : DenomRAM.Prepared A t p s)
    (tq : Disjoint (rg (p+m*n) m) (rg q m)) (tr : Disjoint (rg (p+m*n) m) (rg r n))
    (fr : SameOutside (preparedWrites q r m n) s y) (common : y 220 = (Twice.inputDen A t : ℤ)) :
    DenomRAM.Prepared A t p y := by
  have := lay.xHigh
  have eq : y 220 = s 220 := common.trans h.common.symm
  have cells (a : ℕ) (lo : p ≤ a) (hi : a < p+(m*n+m)) : y a = s a := by
    have no : a ∉ rg q m ∧ a ∉ rg r n := by
      by_cases ha : a < p+m*n
      · have mem := mem_rg.mpr ⟨lo,ha⟩
        exact ⟨Finset.disjoint_left.mp lay.xq mem, Finset.disjoint_left.mp lay.xr mem⟩
      · have mem : a ∈ rg (p+m*n) m := mem_rg.mpr ⟨by omega, by omega⟩
        exact ⟨Finset.disjoint_left.mp tq mem, Finset.disjoint_left.mp tr mem⟩
    simp only [mem_rg] at no
    exact fr a (by rw [preparedWrites, Finset.mem_insert, mem_writes]; omega)
  refine ⟨common, eq.trans h.exactDen, by rw [eq]; exact h.positive,
    fun a b i j => ?_, fun i => ?_, fun i => ?_, h.left_zero, h.right_zero,
    by rw [eq]; exact h.width.1, fun i => ?_⟩
  · have := Edge.flat_bound i j
    exact (cells _ (by omega) (by omega)).trans (h.matrix a b i j)
  · exact (cells _ (by omega) (by omega)).trans (h.left i)
  · exact (cells _ (by omega) (by omega)).trans (h.right i)
  · rw [cells _ (by omega) (by omega)]
    exact h.width.2 i

#print axioms preparedText
#print axioms preparedProgram
#print axioms prepared_keep
#print axioms prepared_bits
#print axioms return_exact
#print axioms prepared_size
#print axioms prepared_clean
#print axioms save_exact

end CVPRelease.ClipRAM
