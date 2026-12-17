module

public import RSA.RAM.Lib.Scalar.IO
public import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticGCD

/-! Nonnegative Euclid for normalization. The preceding block puts the
magnitudes in 33 and 30. The loop returns the gcd in 33. -/

public section

namespace RSA.RAM.Lib.Scalar

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open FasterSVP.GDD26.Lib.Binary (gcdIterations gcdIterations_zero gcdIterations_step)
open RSA.Machine.Primitives

@[expose] def gcdSeedOps : Ops :=
  [.const r[40] 0, .sub r[36] r[40] r[20], .add r[30] r[21] r[40]]

@[expose] def gcdSeed : Text := .seq (block gcdSeedOps)
  (.ifPos r[36] (block [.add r[33] r[36] r[40]]) (block [.add r[33] r[20] r[40]]))

@[expose] def gcdRound : Ops :=
  [.emod r[37] r[33] r[30], .add r[33] r[30] r[40], .add r[30] r[37] r[40]]

@[expose] def gcdLoop : Text := .whilePos r[30] (block gcdRound)

theorem gcdSeed_run {w : Window} {m : Memory} {x y : ℤ}
    (mx : m 20 = x) (my : m 21 = y) (hy : 0 ≤ y)
    (room : 256 < w.hi) (wx : bits x ≤ (w.env 0).width) (wy : bits y ≤ (w.env 0).width) :
    ∃ u k, Steps w gcdSeed m u k ∧ k ≤ 7 ∧
      u 33 = (x.natAbs : ℤ) ∧ u 30 = (y.natAbs : ℤ) ∧ u 40 = 0 ∧ u 20 = x ∧ u 21 = y := by
  let a := evalBlock gcdSeedOps m
  have safe : safeBlock w gcdSeedOps m := by
    simp [gcdSeedOps, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, mx, my, wx, wy]
    omega
  obtain ⟨an, ay, az, ax, ad⟩ : a 36 = -x ∧ a 30 = y ∧ a 40 = 0 ∧ a 20 = x ∧ a 21 = y := by
    simp [a, gcdSeedOps, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, mx, my]
  have guard : bits (a 36) ≤ (w.env 0).width := by simpa [an] using wx
  have arm {r : Reg} {z : ℤ} (hr : a r.val = z) (word : bits z ≤ (w.env 0).width) :
      safeBlock w [.add r[33] r r[40]] a := by
    simp [safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, memoryAddresses,
      operands, hr, az, word, r.isLt.trans room]
    omega
  have yn : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hy
  have start : Steps w (block gcdSeedOps) m a 3 := Steps.block _ safe
  by_cases neg : x < 0
  · have hit : 0 < a 36 := by omega
    have take := Steps.ifTrue (r := r[36]) (b := block [.add r[33] r[20] r[40]])
      hit room guard (Steps.block _ (arm (r := r[36]) an (by simpa using wx)))
    refine ⟨_, _, start.seq take, by decide, ?_⟩
    simp [evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, an, ay, az, ax, ad,
      yn, Int.ofNat_natAbs_of_nonpos neg.le]
  · have miss : ¬0 < a 36 := by omega
    have take := Steps.ifFalse (r := r[36]) (a := block [.add r[33] r[36] r[40]])
      miss room guard (Steps.block _ (arm (r := r[20]) ax wx))
    refine ⟨_, _, start.seq take, by decide, ?_⟩
    simp [evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, show ctl = 256 from rfl, ay, az, ax, ad,
      yn, Int.natAbs_of_nonneg (le_of_not_gt neg)]

@[expose] def gcdWrites : Finset ℕ := {30, 33, 37, ctl}

theorem gcdLoop_run {w : Window} (m : Memory) (a b : ℕ)
    (ma : m 33 = (a : ℤ)) (mb : m 30 = (b : ℤ)) (zero : m 40 = 0)
    (room : 256 < w.hi) (wa : a.size ≤ (w.env 0).width) (wb : b.size ≤ (w.env 0).width) :
    ∃ u, Steps w gcdLoop m u (6*gcdIterations a b+3) ∧
      SameOutside gcdWrites m u ∧ u 33 = (a.gcd b : ℤ) := by
  induction b using Nat.strong_induction_on generalizing a m with
  | ind b ih =>
    have guard : bits (m 30) ≤ (w.env 0).width := mb ▸ wb
    have hc : ctl ∈ gcdWrites := by simp [gcdWrites]
    by_cases bz : b = 0
    · subst b
      have off : ¬0 < m 30 := by omega
      refine ⟨m.update ctl 1, ?_, (SameOutside.refl _ _).update hc 1, ?_⟩
      · simpa [gcdLoop, gcdIterations_zero] using
          Steps.whileDone (r := r[30]) (body := block gcdRound) off room guard
      · simp [Finsupp.update_apply, show ctl = 256 from rfl, ma]
    · have lt := Nat.mod_lt a (Nat.pos_of_ne_zero bz)
      have rem := (Nat.size_le_size lt.le).trans wb
      have wa' : addressBits a ≤ (w.env 0).width := wa
      have wb' : addressBits b ≤ (w.env 0).width := wb
      have wr : bits ((a : ℤ) % (b : ℤ)) ≤ (w.env 0).width := rem
      have safe : safeBlock w gcdRound m := by
        simp [gcdRound, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, Op.eval,
          memoryAddresses, operands, Finsupp.update_apply, ma, mb, zero, wa', wb', wr]
        omega
      have touched : writesIn gcdWrites gcdRound m := by
        simp [gcdRound, gcdWrites, writesIn, Named.Op.lower, bank, Op.writeAddress]
      let v := (evalBlock gcdRound m).update ctl 1
      obtain ⟨va, vb, vz⟩ : v 33 = (b : ℤ) ∧ v 30 = (a%b : ℕ) ∧ v 40 = 0 := by
        simp [v, gcdRound, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
          show ctl = 256 from rfl, ma, mb, zero]
      obtain ⟨u, loop, keep, hg⟩ := ih (a%b) lt v b va vb vz wb rem
      have on : 0 < m 30 := by omega
      have run := Steps.whileMore (r := r[30]) on room guard (Steps.block _ safe) loop
      refine ⟨u, ?_, ((evalBlock_frame touched).update hc 1).trans keep, ?_⟩
      · rw [gcdIterations_step a b bz, show 6*(gcdIterations b (a%b)+1)+3 =
          1+3+2+(6*gcdIterations b (a%b)+3) by omega]
        exact run
      · rwa [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm (a%b) b]

end RSA.RAM.Lib.Scalar
