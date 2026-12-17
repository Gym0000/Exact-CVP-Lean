import ExactCVP.ReleaseSetupBounds

/-!
# Center and window arithmetic

Euclidean quotients implement the two different roundings used by the
endpoints. In the mode computation the final negation preserves the
specified convention at a signed half-integer.
-/

namespace CVPRelease.Setup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open SamplingABI (b T lo count)
open ScalarBounds (ratBits radius lower upper nearest)
open LinftySVP.Random (bits_add_le bits_mul_le)

def radiusOps : Ops :=
  [.const r[23] 4, .mul r[23] r[23] r[21],
   .const r[24] 3, .add r[24] r[224] r[24], .mul r[23] r[23] r[24]]

def lowerOps : Ops :=
  [.const r[21] 0, .sub r[231] r[21] r[222], .ediv r[231] r[231] r[223],
   .sub r[231] r[21] r[231], .sub r[231] r[231] r[23]]

def cellsOps : Ops :=
  [.ediv r[20] r[222] r[223], .add r[20] r[20] r[23], .sub r[20] r[20] r[231],
   .const r[22] 1, .add r[232] r[20] r[22]]

def modeOps : Ops :=
  [.const r[22] (-2), .mul r[20] r[22] r[222], .ediv r[20] r[20] r[223],
   .const r[22] 1, .add r[20] r[20] r[22], .const r[22] 2, .ediv r[20] r[20] r[22],
   .const r[22] 0, .sub r[230] r[22] r[20]]

theorem div_bits (x y : ℤ) : bits (x / y) ≤ bits x :=
  Nat.size_le_size (Int.natAbs_ediv_le_natAbs x y)

theorem neg_bits (x : ℤ) : bits (-x) = bits x := by
  change (-x).natAbs.size = x.natAbs.size
  rw [Int.natAbs_neg]

variable {W : Window} {m : Memory} {q c : ℚ} {w p : ℕ}

/-- Register 24 parks the same tail parameter used later for the trial cap. -/
theorem radius_run (room : 256 < W.hi) (wide : w + p + 5 ≤ (W.env 0).width)
    (hw : ratBits q ≤ w) (width : m 21 = (b q : ℤ)) (prec : m 224 = (p : ℤ)) :
    Runs W (block radiusOps) m 5 {23, 24}
      (fun u => u 23 = (radius q p : ℤ) ∧ u 24 = (T p : ℤ)) := by
  have hb := width_size hw
  have h₄ : bits (4 : ℤ) = 3 := by decide
  have h₃ : bits (3 : ℤ) = 2 := by decide
  have prod := bits_mul_le 4 (b q : ℤ)
  rw [bits_nat, h₄] at prod
  have add := bits_add_le _ _ (show bits (p : ℤ) ≤ p + 2 from
    (size_self p).trans (by omega)) (show bits (3 : ℤ) ≤ p + 2 by omega)
  have := size_self p
  refine Runs.block radiusOps ?_ ?_ ?_
  · simp [radiusOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, width, prec, addressBits, FasterSVP.RAM.bitsN]
    omega
  · simp [radiusOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [radiusOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, width, prec,
      radius, T, b]

theorem lower_run (room : 256 < W.hi) (wide : w + p + 5 ≤ (W.env 0).width)
    (hq : 0 < q) (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) (hp : 1 ≤ p)
    (input : SamplingABI.Input m q c p) (rad : m 23 = (radius q p : ℤ)) :
    Runs W (block lowerOps) m 5 {21, 231} (fun u => u 231 = lo q c p) := by
  obtain ⟨hn, hd⟩ := ScalarBounds.ratBits_le.mp hc
  change bits c.num ≤ w at hn
  have hr := radius_size hq hw hp
  have zero : bits (0 : ℤ) = 0 := rfl
  have div := div_bits (-c.num) c.den
  rw [neg_bits] at div
  refine Runs.block lowerOps ?_ ?_ ?_
  · simp [lowerOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, input.cnum, input.cden, rad,
      addressBits, FasterSVP.RAM.bitsN, neg_bits]
    omega
  · simp [lowerOps, writesIn, Named.Op.lower, Op.writeAddress]
  · change evalBlock lowerOps m 231 = lower c (radius q p)
    simp [lowerOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      input.cnum, input.cden, rad, lower]

/-- Subtract the lower endpoint before adding one. Register 20 thus
contains the exact natural input for the index length calculation. -/
theorem cells_run (room : 256 < W.hi) (wide : w + p + 5 ≤ (W.env 0).width)
    (hq : 0 < q) (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) (hp : 1 ≤ p)
    (input : SamplingABI.Input m q c p) (rad : m 23 = (radius q p : ℤ))
    (lv : m 231 = lo q c p) :
    Runs W (block cellsOps) m 5 {20, 22, 232}
      (fun u => u 20 = ((count q c p - 1 : ℕ) : ℤ) ∧ u 232 = (count q c p : ℤ)) := by
  obtain ⟨hn, hd⟩ := ScalarBounds.ratBits_le.mp hc
  change bits c.num ≤ w at hn
  have hr := radius_size hq hw hp
  have div := (div_bits c.num c.den).trans hn
  have hi := bits_add_le _ _ (div.trans (by omega : w ≤ w + p + 4))
    (show bits (radius q p : ℤ) ≤ w + p + 4 from hr)
  have hl : bits (lo q c p) ≤ w + p + 4 := by
    rw [SamplingABI.lo_eq hq]
    have h := (ScalarBounds.endpoint_signedBits hq hw hc hp).1
    rw [ScalarBounds.signedBits_eq, ScalarBounds.scalarBudgetT_eq] at h
    exact Nat.le_of_succ_le_succ h
  have gap := endpoint_gap q c p
  have diff : bits (upper c (radius q p) - lo q c p) ≤ w + p + 5 := by
    rw [gap.1, bits_nat, ← index_eq]
    exact index_le hq hw hp c
  unfold upper at diff gap
  have one : bits (1 : ℤ) = 1 := rfl
  refine Runs.block cellsOps ?_ ?_ ?_
  · simp [cellsOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, input.cnum, input.cden, rad, lv,
      addressBits, FasterSVP.RAM.bitsN]
    omega
  · simp [cellsOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simpa [cellsOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      input.cnum, input.cden, rad, lv] using gap

theorem mode_run (room : 256 < W.hi) (wide : w + 3 ≤ (W.env 0).width)
    (hc : ratBits c ≤ w) (num : m 222 = c.num) (den : m 223 = (c.den : ℤ)) :
    Runs W (block modeOps) m 9 {20, 22, 230} (fun u => u 230 = nearest c) := by
  obtain ⟨hn, hd⟩ := ScalarBounds.ratBits_le.mp hc
  change bits c.num ≤ w at hn
  have zero : bits (0 : ℤ) = 0 := rfl
  have one : bits (1 : ℤ) = 1 := rfl
  have two : bits (2 : ℤ) = 2 := rfl
  have negTwo : bits (-2 : ℤ) = 2 := rfl
  have mul : bits (-2 * c.num) ≤ w + 2 := (bits_mul_le _ _).trans (by omega)
  have div := (div_bits (-2 * c.num) c.den).trans mul
  have add := bits_add_le _ _ div (show bits (1 : ℤ) ≤ w + 2 by omega)
  have half := (div_bits (-2 * c.num / c.den + 1) 2).trans add
  refine Runs.block modeOps ?_ ?_ ?_
  · simp [modeOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, num, den, addressBits, FasterSVP.RAM.bitsN, -neg_mul]
    omega
  · simp [modeOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [modeOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      num, den, nearest]

end CVPRelease.Setup
