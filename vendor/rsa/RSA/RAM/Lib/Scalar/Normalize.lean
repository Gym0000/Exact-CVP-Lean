module

public import RSA.RAM.Lib.Scalar.Unary
public import RSA.RAM.Lib.Scalar.Gcd
public import LinftySVP.Layered.Impl.ReduceBasis.Normalize
meta import LinftySVP.Layered.Impl.ReduceBasis.Normalize

/-! Orient the denominator, compute the gcd of the magnitudes, then divide
both words exactly. A zero denominator is oriented to 0/1. -/

public section

namespace RSA.RAM.Lib.Scalar

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl
open Kit
open FasterSVP.GDD26.Lib.Binary (gcdIterations_le_size)
open RSA.Machine.Primitives

@[expose] def orientText : Text := bankText% ReduceBasis.Normalize.signCode

theorem orientText_eq : orientText = ReduceBasis.Normalize.signCode := rfl

@[expose] def normDivide : Ops := [.ediv r[20] r[20] r[33], .ediv r[21] r[21] r[33]]

@[expose] def normCore : Text := .seq orientText (.seq gcdSeed (.seq gcdLoop (block normDivide)))

theorem normCore_run {w : Window} {m : Memory} (x y : ℤ) (B : ℕ)
    (mx : m 20 = x) (my : m 21 = y) (room : 256 < w.hi)
    (wx : bits x ≤ B) (wy : bits y ≤ B) (one : 1 ≤ B) (wide : B ≤ (w.env 0).width) :
    let q : ℚ := (x : ℚ) / (y : ℚ)
    ∃ u k, Trace w temps normCore m u k ∧ k ≤ 22 + 12*B ∧
      u 20 = q.num ∧ u 21 = (q.den : ℤ) ∧ bits (u 20) ≤ B ∧ bits (u 21) ≤ B := by
  obtain ⟨a, i, orient, hi, _, pos, wp, wq, same⟩ :=
    ReduceBasis.Normalize.orient x y mx my B wx wy one room wide
  let p := a 20
  let d := a 21
  have pBits : bits p ≤ B := wp
  have dBits : bits d ≤ B := wq
  have value : (p : ℚ) / (d : ℚ) = (x : ℚ) / (y : ℚ) := same
  have positive : 0 < d := pos
  obtain ⟨v, j, seed, hj, va, vb, vz, vp, vd⟩ :=
    gcdSeed_run (x := p) (y := d) rfl rfl positive.le room (pBits.trans wide) (dBits.trans wide)
  obtain ⟨t, loop, keep, hg⟩ := gcdLoop_run v p.natAbs d.natAbs va vb vz room
    (pBits.trans wide) (dBits.trans wide)
  have count := gcdIterations_le_size p.natAbs d.natAbs
  have wn : d.natAbs.size ≤ B := dBits
  have tp : t 20 = p := (keep 20 (by simp [gcdWrites, show ctl = 256 from rfl])).trans vp
  have td : t 21 = d := (keep 21 (by simp [gcdWrites, show ctl = 256 from rfl])).trans vd
  have gcd : t 33 = (Int.gcd p d : ℤ) := hg
  have wg : bits (t 33) ≤ (w.env 0).width := by
    rw [gcd]
    exact (Nat.size_le_size (Int.gcd_le_natAbs_right p positive.ne')).trans (dBits.trans wide)
  have safe : safeBlock w normDivide t := by
    simp [normDivide, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, tp, td, pBits.trans wide, dBits.trans wide, wg]
    omega
  have steps : Steps w normCore m (evalBlock normDivide t) (i+(j+(_+2))) :=
    (orientText_eq.symm ▸ orient).seq (seed.seq (loop.seq (Steps.block _ safe)))
  have trace := Trace.ofDirect steps (by rfl)
  obtain ⟨num, den⟩ := LinftySVP.Implementation.FractionNormalize.canonical_fields p d positive
  obtain ⟨numBits, denBits⟩ :=
    LinftySVP.Implementation.FractionNormalize.canonical_width p d positive B pBits dBits
  rw [value] at num den numBits denBits
  have out : (evalBlock normDivide t) 20 = ((x : ℚ) / (y : ℚ)).num ∧
      (evalBlock normDivide t) 21 = (((x : ℚ) / (y : ℚ)).den : ℤ) := by
    simp [normDivide, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
      tp, td, gcd, num.symm, den.symm]
  exact ⟨_, _, trace, by omega, out.1, out.2, out.1 ▸ numBits, out.2 ▸ denBits⟩

end RSA.RAM.Lib.Scalar
