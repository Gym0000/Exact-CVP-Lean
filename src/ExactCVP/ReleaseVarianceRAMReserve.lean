import ExactCVP.ReleaseVarianceRAMLayout

/-! # Computing the common chunk stride and the total reservation -/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open ScalarBounds (attempts size_mul)
open IntegerReverse (tapeBits)

variable {W : Window} {m : Memory} {k p H w : ℕ}

/-- Works at precision zero too. -/
theorem limit_bits (p : ℕ) : (attempts p).size ≤ 2*p+36 := by
  have h := Setup.size_self (p+3)
  have c : Nat.size 774840978 ≤ 30 := by decide
  have t := size_mul c (size_mul h h)
  rw [attempts, show Nat.pow (p+3) 2 = (p+3)*(p+3) from pow_two (p+3)]
  exact t.trans (by omega)

theorem stride_bits (hw : w ≤ rawWidth H) (k p : ℕ) :
    (tapeBound w p).size ≤ width k H p ∧ (tapeBits k w p).size ≤ width k H p := by
  have h := size_mul (limit_bits p) (Setup.size_self (w+4*p+42))
  exact ⟨h.trans (by unfold width; omega),
    (size_mul (Setup.size_self k) h).trans (by unfold width; omega)⟩

theorem limit_run (room : 256 < W.hi) (wide : 2*p+36 ≤ (W.env 0).width)
    (prec : m 255 = (p : ℤ)) :
    Runs W (block limitOps) m 5 {20, 21} (fun u => u 20 = (attempts p : ℤ)) := by
  have hp : addressBits p ≤ p := Setup.size_self p
  have ht : bits ((p : ℤ)+3) ≤ p+3 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (show bits ((p+3 : ℕ) : ℤ) ≤ p+3 from Setup.size_self _)
  have sq := LinftySVP.Random.bits_mul_le ((p : ℤ)+3) ((p : ℤ)+3)
  have coeff : bits (774840978 : ℤ) ≤ 30 := by decide
  have three : bits (3 : ℤ) ≤ 2 := by decide
  apply Runs.block limitOps
  · simp [limitOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, prec]
    omega
  · simp [limitOps, writesIn, Named.Op.lower, writeAddress]
  · rw [Setup.attempts_cast]
    simp [limitOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, prec, SamplingABI.T]

theorem stride_run {t : ℕ} (wc : addressBits t ≤ 2*p+36) (room : 256 < W.hi) (wide : width k H p ≤ (W.env 0).width)
    (hw : w ≤ rawWidth H) (prec : m 255 = (p : ℤ)) (peak : m 212 = (w : ℤ))
    (count : m 251 = (k : ℤ)) (cap : m 20 = (t : ℤ)) :
    Runs W (block strideOps) m 7 reserveWrites (fun u =>
      u 254 = ((t*(w+4*p+42) : ℕ) : ℤ) ∧ u 213 = ((k*(t*(w+4*p+42)) : ℕ) : ℤ)) := by
  have four : bits (4 : ℤ) ≤ 3 := by decide
  have lit : bits (42 : ℤ) ≤ 6 := by decide
  have hp : addressBits p ≤ p := Setup.size_self _
  have hk : addressBits k ≤ k := Setup.size_self _
  have wm : addressBits w ≤ rawWidth H := (Setup.size_self w).trans hw
  have mul : bits (4 * (p : ℤ)) ≤ 4*p := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (show bits ((4*p : ℕ) : ℤ) ≤ 4*p from Setup.size_self _)
  have add : bits ((w : ℤ)+4*p) ≤ w+4*p := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      (show bits ((w+4*p : ℕ) : ℤ) ≤ w+4*p from Setup.size_self _)
  have sum : bits ((w : ℤ)+4*p+42) ≤ w+4*p+42 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      (show bits ((w+4*p+42 : ℕ) : ℤ) ≤ w+4*p+42 from Setup.size_self _)
  have prod : bits ((t : ℤ) * ((w : ℤ)+4*p+42)) ≤ (W.env 0).width := by
    have bd : (t*(w+4*p+42)).size ≤ (W.env 0).width :=
      (size_mul wc (Setup.size_self _)).trans (by unfold width at wide; omega)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      (show bits ((t*(w+4*p+42) : ℕ) : ℤ) ≤ (W.env 0).width from bd)
  refine Runs.block strideOps ?_ ?_ ⟨?_, ?_⟩
  · unfold width at wide
    simp [strideOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, prec, peak, count, cap]
    omega
  · simp [strideOps, writesIn, Named.Op.lower, writeAddress, reserveWrites]
  all_goals simp [strideOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, prec, peak,
    count, cap]

theorem reserve_run (room : 256 < W.hi) (wide : width k H p ≤ (W.env 0).width)
    (hw : w ≤ rawWidth H) (prec : m 255 = (p : ℤ)) (peak : m 212 = (w : ℤ))
    (count : m 251 = (k : ℤ)) :
    Runs W reserve m 12 reserveWrites (fun u =>
      u 254 = (tapeBound w p : ℤ) ∧ u 213 = (tapeBits k w p : ℤ)) := by
  have hi : 2*p+36 ≤ (W.env 0).width := by unfold width at wide; omega
  have path := (limit_run room hi prec).seq fun _ f c =>
    stride_run (t := attempts p) (limit_bits p) room wide hw ((f 255 (by decide)).trans prec)
      ((f 212 (by decide)).trans peak) ((f 251 (by decide)).trans count) c
  exact path.mono (by decide) le_rfl (fun _ _ h => h)

#print axioms reserve
#print axioms stride_bits
#print axioms reserve_run

end CVPRelease.VarianceRAM
