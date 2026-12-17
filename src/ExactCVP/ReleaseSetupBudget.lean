import ExactCVP.ReleaseSetupCenter

/-!
# Trial limit, coin precision and tape length

The tail parameter is read from the output of the radius block. The
square is one multiplication. The third division loop counts the bits
of the predecessor of this computed trial limit.
-/

namespace CVPRelease.Setup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open SamplingABI (T indexSize blockSize tapeSize)
open ScalarBounds (ratBits attempts)
open LinftySVP.Random (bits_add_le bits_mul_le)

def attemptsOps : Ops :=
  [.mul r[20] r[24] r[24], .const r[22] 774840978, .mul r[235] r[22] r[20],
   .const r[22] 1, .sub r[20] r[235] r[22]]

def finishOps : Ops :=
  [.const r[22] 5, .add r[234] r[224] r[22], .add r[234] r[234] r[21],
   .add r[20] r[233] r[234], .mul r[236] r[235] r[20]]

def budgetText : Text :=
  .seq (block attemptsOps) (.seq sizeText (block finishOps))

def budgetWrites : Finset ℕ := loopWrites ∪ {234, 235, 236}

variable {W : Window} {m : Memory} {q c : ℚ} {w p : ℕ}

theorem attempts_cast (p : ℕ) :
    (attempts p : ℤ) = 774840978 * ((T p : ℤ) * (T p : ℤ)) := by
  change ((774840978 * (T p) ^ 2 : ℕ) : ℤ) = _
  rw [sq]
  push_cast
  rfl

theorem attempts_run (room : 256 < W.hi) (wide : 2 * p + 32 ≤ (W.env 0).width)
    (hp : 1 ≤ p) (tail : m 24 = (T p : ℤ)) :
    Runs W (block attemptsOps) m 5 {20, 22, 235}
      (fun u => u 235 = (attempts p : ℤ) ∧ u 20 = ((attempts p - 1 : ℕ) : ℤ)) := by
  have ht : (T p).size ≤ p + 3 := size_self _
  have prod := bits_mul_le (T p : ℤ) (T p : ℤ)
  rw [bits_nat] at prod
  have coeff : bits (774840978 : ℤ) ≤ 30 := by decide
  have one : bits (1 : ℤ) = 1 := rfl
  have limit : bits (774840978 * ((T p : ℤ) * (T p : ℤ))) ≤ 2 * p + 32 := by
    rw [← attempts_cast, bits_nat]
    exact ScalarBounds.attempts_size hp
  refine Runs.block attemptsOps ?_ ?_ ?_
  · simp [attemptsOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, tail, addressBits, FasterSVP.RAM.bitsN]
    omega
  · simp [attemptsOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [attemptsOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      tail, Int.natCast_sub (ScalarBounds.attempts_pos p), attempts_cast]

/-- The output of the last two blocks, separate from the framed window data. -/
structure Budget (m : Memory) (q c : ℚ) (p : ℕ) : Prop where
  coinBits : m 234 = (SamplingABI.h p : ℤ)
  cap : m 235 = (attempts p : ℤ)
  total : m 236 = (tapeSize q c p : ℤ)

private theorem finish_raw {i j n d : ℕ} (room : 256 < W.hi) (wide : d + 3 ≤ (W.env 0).width)
    (hd : 3 ≤ d) (hp : p.size ≤ d) (hi : i.size ≤ d) (hj : j.size ≤ d) (hn : n.size ≤ d)
    (prec : m 224 = (p : ℤ)) (ix : m 233 = (i : ℤ)) (cap : m 235 = (j : ℤ)) (len : m 21 = (n : ℤ)) :
    Runs W (block finishOps) m 5 {20, 22, 234, 236}
      (fun u => u 234 = (p : ℤ) + 5 + n ∧ u 236 = (j : ℤ) * (i + ((p : ℤ) + 5 + n))) := by
  have five : bits (5 : ℤ) = 3 := by decide
  have add := bits_add_le _ _ (show bits (p : ℤ) ≤ d from hp)
    (show bits (5 : ℤ) ≤ d by omega)
  have hc := bits_add_le _ _ add (show bits (n : ℤ) ≤ d + 1 from hn.trans (Nat.le_succ _))
  have hb := bits_add_le _ _ (show bits (i : ℤ) ≤ d + 1 + 1 from hi.trans (by omega)) hc
  refine Runs.block finishOps ?_ ?_ ?_
  · simp [finishOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, prec, ix, cap, len,
      addressBits, FasterSVP.RAM.bitsN]
    omega
  · simp [finishOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [finishOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, prec, ix, cap, len]

theorem finish_run (room : 256 < W.hi) (wide : wordBound w p ≤ (W.env 0).width)
    (hq : 0 < q) (hw : ratBits q ≤ w) (hp : 1 ≤ p)
    (prec : m 224 = (p : ℤ)) (ix : m 233 = (indexSize q c p : ℤ))
    (cap : m 235 = (attempts p : ℤ)) (len : m 21 = ((attempts p - 1).size : ℤ)) :
    Runs W (block finishOps) m 5 {20, 22, 234, 236} (fun u => Budget u q c p) := by
  unfold wordBound at wide
  have hi := (size_self _).trans (index_le hq hw hp c)
  have hj := ScalarBounds.attempts_size hp
  have hl := (size_self _).trans ((Nat.size_le_size (Nat.sub_le (attempts p) 1)).trans hj)
  apply (finish_raw (d := w + 2 * p + 32) room (by omega) (by omega)
    ((size_self p).trans (by omega)) (hi.trans (by omega)) (hj.trans (by omega))
    (hl.trans (by omega)) prec ix cap len).result
  rintro u fr ⟨coin, total⟩
  refine ⟨?_, (fr 235 (by decide)).trans cap, ?_⟩
  · simpa only [coin_eq, Nat.cast_add, Nat.cast_ofNat] using coin
  · simpa only [tapeSize, blockSize, coin_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using total

/-- The cap contributes at most `2*p+32` divisions, regardless of its value. -/
theorem budget_run (room : 256 < W.hi) (wide : wordBound w p ≤ (W.env 0).width)
    (hq : 0 < q) (hw : ratBits q ≤ w) (hp : 1 ≤ p)
    (prec : m 224 = (p : ℤ)) (ix : m 233 = (indexSize q c p : ℤ)) (tail : m 24 = (T p : ℤ)) :
    Runs W budgetText m (14 * p + 238) budgetWrites (fun u => Budget u q c p) := by
  have fits : 2 * p + 32 ≤ (W.env 0).width := by unfold wordBound at wide; omega
  have len := (Nat.size_le_size (Nat.sub_le (attempts p) 1)).trans (ScalarBounds.attempts_size hp)
  have first := attempts_run room fits hp tail
  have path := first.seq (fun _ fr v =>
    (size_run room (by omega) (len.trans fits) v.2).seq fun _ fr' value =>
      finish_run room wide hq hw hp
        ((fr' 224 (by decide)).trans ((fr 224 (by decide)).trans prec))
        ((fr' 233 (by decide)).trans ((fr 233 (by decide)).trans ix))
        ((fr' 235 (by decide)).trans v.1) value)
  exact path.mono (by decide)
    (by omega) (fun _ _ h => h)

end CVPRelease.Setup
