import ExactCVP.ReleaseCorrFuelMeasure

/-! # Fixed correction fuel program and the final addition block -/

namespace CVPRelease.CorrFuel

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add Instr)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {s u : Memory} {m n p d x y : ℕ} {A : Basis m n} {q : ℚ}

structure Args (m n p d x y : ℕ) (s : Memory) : Prop extends Header m n p s where
  depth : s 131 = (d : ℤ)
  num : s 132 = (x : ℤ)
  den : s 133 = (y : ℤ)

structure Common (A : Basis m n) (s : Memory) : Prop where
  product : s 220 = (SquareQuery.common A : ℤ)
  length : s 221 = ((SquareQuery.common A).size : ℤ)

structure Quotient (q : ℚ) (s : Memory) : Prop extends Reduced q s where
  length : s 223 = (q.num.natAbs.size : ℤ)

/-- Six observable intermediate values remain available after the return. -/
structure Measures (A : Basis m n) (d : ℕ) (q : ℚ) (s : Memory) : Prop where
  common : Common A s
  quotient : Quotient q s
  depth : s 222 = (d.size : ℤ)

structure Result (A : Basis m n) (d : ℕ) (q : ℚ) (s : Memory) : Prop
    extends Measures A d q s where
  cap : s 126 = (CleanList.cap A d q : ℤ)

def commonText : Text := .seq productText (measure r[220] r[221])
def quotientText : Text := .seq reduceText (measure r[224] r[223])
def samples : Text := .seq (.seq commonText quotientText) (measure r[131] r[222])

def finish : Ops :=
  [.add r[126] r[221] r[221], .add r[126] r[126] r[222], .add r[126] r[126] r[223],
   .const r[22] 4, .add r[126] r[126] r[22]]

/-- No runtime parameters are used to construct the text. -/
def text : Text := .seq samples (block finish)
def code (pc : ℕ) : Program := fragment ctl (lowered text) pc

theorem clean : RSA.Machine.Primitives.coinFree (lowered text) = true := rfl
theorem text_size : (lowered text).size = 102 := rfl
theorem code_length (pc : ℕ) : (code pc).length = 102 :=
  (LinftySVP.Algorithm.Structured.fragment_length ..).trans text_size

def commonWrites := productWrites ∪ (bankWrites ∪ {221})
def quotientWrites := reduceWrites ∪ (bankWrites ∪ {223})
def sampleWrites := (commonWrites ∪ quotientWrites) ∪ (bankWrites ∪ {222})
def writes : Finset ℕ := sampleWrites ∪ {22,126}

theorem mem_common {i : ℕ} : i ∈ commonWrites ↔
    (20 ≤ i ∧ i ≤ 40) ∨ i = 256 ∨ (210 ≤ i ∧ i ≤ 212) ∨ i = 220 ∨ i = 221 := by
  simp only [commonWrites, Finset.mem_union, Finset.mem_singleton, mem_bank, mem_product]
  omega

theorem mem_quotient {i : ℕ} : i ∈ quotientWrites ↔
    (20 ≤ i ∧ i ≤ 40) ∨ i = 256 ∨ (223 ≤ i ∧ i ≤ 225) := by
  simp only [quotientWrites, reduceWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, mem_bank]
  omega

theorem mem_writes {i : ℕ} : i ∈ writes ↔
    (20 ≤ i ∧ i ≤ 40) ∨ i = 126 ∨ (210 ≤ i ∧ i ≤ 212) ∨ (220 ≤ i ∧ i ≤ 225) ∨ i = 256 := by
  simp only [writes, sampleWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, mem_common, mem_quotient, mem_bank]
  omega

/-- Only lengths enter the cost functions. Here g bounds one basis field,
e counts depth bits, and b bounds the combined raw quotient widths. -/
def width (m n g e b : ℕ) := m+n+2*(1+m*n*g)+e+b+4
def commonTicks (m n g : ℕ) := productTicks m n + countTicks (1+m*n*g)
def quotientTicks (b : ℕ) := reduceTicks b + countTicks b
def sampleTicks (m n g e b : ℕ) := commonTicks m n g + quotientTicks b + countTicks e
def ticks (m n g e b : ℕ) := sampleTicks m n g e b + 5

theorem ticks_eq (m n g e b : ℕ) :
    ticks m n g e b = 75 + 9*(m*n) + 7*(m*n*g) + 7*e + 19*b := by
  unfold ticks sampleTicks commonTicks quotientTicks countTicks productTicks reduceTicks
    DenomRAM.firstTicks
  omega

theorem finish_run (room : 256 < W.hi) (v : Measures A d q s)
    (wide : 2*(SquareQuery.common A).size+d.size+q.num.natAbs.size+4 ≤ (W.env 0).width) :
    Runs W (block finish) s 5 {22,126} (Result A d q) := by
  let c := (SquareQuery.common A).size
  let e := d.size
  let a := q.num.natAbs.size
  change 2*c+e+a+4 ≤ _ at wide
  have hc : s 221 = (c:ℤ) := v.common.length
  have he : s 222 = (e:ℤ) := v.depth
  have ha : s 223 = (a:ℤ) := v.quotient.length
  have wc : addressBits c ≤ (W.env 0).width := (Setup.size_self c).trans (by omega)
  have we : addressBits e ≤ (W.env 0).width := (Setup.size_self e).trans (by omega)
  have wa : addressBits a ≤ (W.env 0).width := (Setup.size_self a).trans (by omega)
  have w₂ : bits ((c:ℤ)+c) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]; exact (Setup.size_self _).trans (by omega)
  have w₃ : bits ((c:ℤ)+c+e) ≤ (W.env 0).width := by
    rw [← Nat.cast_add, ← Nat.cast_add]; exact (Setup.size_self _).trans (by omega)
  have w₄ : bits ((c:ℤ)+c+e+a) ≤ (W.env 0).width := by
    rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add]
    exact (Setup.size_self _).trans (by omega)
  have four : bits (4:ℤ) ≤ (W.env 0).width := address_word (i := 4) (by omega)
  have run : Runs W (block finish) s 5 {22,126}
      (fun z => z 126 = (CleanList.cap A d q : ℤ)) := by
    refine Runs.block finish ?_ ?_ ?_
    · simp [finish, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
        memoryAddresses, Finsupp.update_apply, hc, he, ha, wc, we, wa, w₂, w₃, w₄, four]
      omega
    · simp [finish, writesIn, Named.Op.lower, writeAddress]
    · rw [cap_eq, two_mul]
      simp [finish, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, hc, he, ha, c, e, a]
  apply run.result
  intro z fr out
  exact ⟨⟨⟨(fr 220 (by decide)).trans v.common.product, (fr 221 (by decide)).trans hc⟩,
    ⟨⟨(fr 224 (by decide)).trans v.quotient.num, (fr 225 (by decide)).trans v.quotient.den⟩,
    (fr 223 (by decide)).trans ha⟩, (fr 222 (by decide)).trans he⟩, out⟩

#print axioms text
#print axioms code
#print axioms ticks
#print axioms writes
#print axioms finish_run

end CVPRelease.CorrFuel
