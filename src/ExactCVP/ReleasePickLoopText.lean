import ExactCVP.ReleasePickLoopSearch

/-!
# Fixed text for dyadic rounding and the complete candidate loop

The descriptor and m are in 200–204, n is in 205, and the unreduced
variance is in 208–209. Cells 206 and 207 start unconstrained. The code
writes N and the current R there, so the scan can use its ordinary ABI.

40–41 hold one and zero, 42 holds twice n, 43 the signed residual,
44 the logarithm, 45 the cube, 46 the remaining count and 47 the index.
48 holds the fixed multiplier and 49 is temporary. The five winning
words in 50–54 are the index, both cuts, gap and power, in that order.
-/

namespace CVPRelease.PickLoop

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open CVP.Parameters (ell)
open PickScan
open ExpLoop (Exact)

/-- Initialize the comparison against the first power of two. -/
def beginOps : Ops :=
  [.const r[40] 1, .const r[41] 0, .add r[42] r[205] r[205],
   .const r[206] 1, .const r[44] 0, .sub r[43] r[42] r[206]]

def doubleOps : Ops :=
  [.add r[206] r[206] r[206], .add r[44] r[44] r[40], .sub r[43] r[42] r[206]]

def rounding : Text := .seq (block beginOps) (.whilePos r[43] (block doubleOps))

/-- Form N², N⁴, N⁸, N¹⁶, and finally N²⁴, leaving N intact. -/
def multiplierOps : Ops :=
  [.mul r[48] r[206] r[206], .mul r[48] r[48] r[48], .mul r[48] r[48] r[48],
   .mul r[49] r[48] r[48], .mul r[48] r[49] r[48]]

def seedOps : Ops :=
  [.mul r[45] r[44] r[44], .mul r[45] r[45] r[44], .add r[46] r[45] r[41],
   .const r[47] 0, .const r[207] 1, .add r[53] r[204] r[40]]

def prepare : Text := .seq rounding (.seq (block multiplierOps) (block seedOps))

/-- At the call site 47 is one-based and 207 already holds its power. -/
def nextOps : Ops :=
  [.sub r[46] r[46] r[40], .add r[47] r[47] r[40], .mul r[207] r[207] r[48]]

def saveOps : Ops :=
  [.add r[50] r[47] r[41], .add r[51] r[33] r[41], .add r[52] r[20] r[41],
   .add r[53] r[34] r[41], .add r[54] r[207] r[41]]

def select : Text :=
  .seq (.atom (.sub r[49] r[53] r[34])) (.ifPos r[49] (block saveOps) .skip)

def visit : Text := .seq (block nextOps) (.seq PickScan.pair select)

def candidates : Text := .whilePos r[46] visit

/-- The full returning fragment has exactly one occurrence of the pair kernel. -/
def text : Text := .seq prepare candidates

def writes : Finset ℕ :=
  pairWrites ∪ {40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,206,207}

def nextWrites : Finset ℕ := {46,47,207}
def selectWrites : Finset ℕ := {49,50,51,52,53,54,256}

theorem mem_writes {r : ℕ} : r ∈ writes ↔
    (20 ≤ r ∧ r ≤ 28) ∨ (30 ≤ r ∧ r ≤ 37) ∨ (40 ≤ r ∧ r ≤ 54) ∨
    r = 206 ∨ r = 207 ∨ r = 256 := by
  simp only [writes, Finset.mem_union, mem_pair, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem pair_sub : pairWrites ⊆ writes := Finset.subset_union_left
theorem next_sub : nextWrites ⊆ writes := by decide
theorem select_sub : selectWrites ⊆ writes := by decide
theorem card_writes : writes.card = 35 := by decide

theorem separated {d : Arrays} (nb : 256 < d.nb) (db : 256 < d.db) (m : ℕ) :
    Apart d m writes := by
  constructor <;> intro r <;>
    simp only [Arrays.num, Arrays.den, mem_writes] <;> omega

theorem prepare_size : (lowered prepare).size = 25 := rfl
theorem visit_size : (lowered visit).size = 80 := rfl
theorem text_size : (lowered text).size = 110 := rfl
theorem text_clean : coinFree (lowered text) = true := rfl
open VarianceRAM (checked nextUses transferReg)

private theorem join_checked {a b : Program} (ha : checked a = true)
    (hb : checked b = true) : checked (a ++ b) = true := by
  induction a with
  | nil => exact hb
  | cons op tail ih =>
    rw [checked, Bool.and_eq_true, Bool.and_eq_true] at ha
    rw [List.cons_append, checked, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨ha.1.1, ?_⟩, ih ha.2⟩
    have h := ha.1.2
    unfold nextUses at h ⊢
    cases eq : transferReg op with
    | none => rfl
    | some r =>
      rw [eq] at h
      cases tail with
      | nil => cases h
      | cons => exact h

theorem text_checked : checked (CenterRAM.image text) = true := by
  change checked (fragment ctl (.seq (lowered prepare) (lowered candidates)) 0) = true
  rw [LinftySVP.Algorithm.Structured.fragment_seq]
  exact join_checked rfl rfl

#print axioms text
#print axioms writes
#print axioms text_checked

end CVPRelease.PickLoop
