import ExactCVP.ReleaseWeightJoinPackLoop

/-! # Weighting register setup and the complete packing call -/

namespace CVPRelease.WeightJoin

open LinftySVP.Algorithm (Memory bits addressBits State Program Instr run instructionCost space init)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open WeighAll (Fraction)
open Spec (Basis Coeff)

variable {W : Window} {s : Memory} {o N b p m h : ℕ} {D : ℤ} {Q : ℚ} {v : Fin N → Fraction}

structure Installed (o N b : ℕ) (D : ℤ) (s : Memory) : Prop where
  one : s 25 = 1
  square : s 26 = D*D
  left : s 30 = (N : ℤ)
  precision : s 210 = (b : ℤ)
  dst : s 220 = (pairs o N : ℤ)
  count : s 221 = (N : ℤ)
  weight : s 222 = (weights o N : ℤ)
  cumulative : s 223 = (sums o N : ℤ)

theorem install_run (a : Area W o N) (hd : Header p m h N D Q b s)
    (addr : s 216 = (o : ℤ)) (wd : bits D ≤ (W.env 0).width) (wb : b ≤ (W.env 0).width) :
    Runs W install s 9 installWrites (Installed o N b D) := by
  have room := a.room
  have top := a.fit
  have w1 : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wo : addressBits o ≤ (W.env 0).width := address_word (by omega)
  have wn : addressBits N ≤ (W.env 0).width := address_word (by omega)
  have wp : addressBits b ≤ (W.env 0).width := (Nat.size_le.mpr Nat.lt_two_pow_self).trans wb
  have ww : bits ((N : ℤ)+N) ≤ (W.env 0).width := by
    simpa using address_word (w := W) (i := N+N) (by omega)
  have wa : bits ((o : ℤ)+N) ≤ (W.env 0).width := by
    simpa using address_word (w := W) (i := o+N) (by omega)
  have wt : bits ((o : ℤ)+N+(N+N : ℤ)) ≤ (W.env 0).width := by
    simpa using address_word (w := W) (i := o+N+(N+N)) (by omega)
  apply Runs.block
  · simp [safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, memoryAddresses, operands, Finsupp.update_apply,
      addr, hd.count, hd.scale, hd.precision, wo, wn, wd, wp, ww, wa, wt]
    omega
  · simp [writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress,
      mem_installWrites]
  · constructor <;> simp [evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, addr, hd.count, hd.scale, hd.precision, sums, weights, pairs, two_mul]

/-- Every register and both words of every score required by full_runs. -/
structure Ready (o b : ℕ) (v : Fin N → Fraction) (Q : ℚ) (s : Memory) : Prop where
  input : WeighAll.Inputs s (pairs o N) (weights o N) b v (Fraction.ofRat Q)
  addr : s 223 = (sums o N : ℤ)
  raw : Raw o v s

theorem pack_run (a : Area W o N) (hd : Header p m h N D Q b s)
    (addr : s 216 = (o : ℤ)) (raw : Raw o v s) (same : ∀ i, ((v i).den : ℤ) = D*D)
    (wd : bits D ≤ (W.env 0).width) (wb : b ≤ (W.env 0).width)
    (wide : ∀ i, WeighAll.fieldBits (v i) ≤ (W.env 0).width) :
    Runs W packText s (packTicks N) (packWrites o N) (Ready o b v Q) := by
  have high := a.high
  apply (install_run a hd addr wd wb).seq
  intro t f reg
  have init : Packing o D v N t := by
    refine ⟨(f 216 (by simp [mem_installWrites])).trans addr, reg.dst, reg.one, reg.square,
      reg.left, ?_, fun i hi => False.elim (i.isLt.not_ge hi)⟩
    intro i
    exact (f _ (by rw [mem_installWrites]; omega)).trans (raw i)
  apply (pack_loop_run a init same wide).result
  intro z g done
  have sameReg (i : ℕ) (lo : 210 ≤ i) (hi : i ≤ 223) : z i = t i :=
    g _ (by rw [mem_loopWrites]; unfold pairs; omega)
  refine ⟨⟨⟨done.dst, (sameReg 221 (by decide) (by decide)).trans reg.count,
    fun i => (done.done i (Nat.zero_le _)).1, fun i => (done.done i (Nat.zero_le _)).2⟩,
    ⟨(sameReg 210 le_rfl (by decide)).trans reg.precision, ?_, ?_,
      (sameReg 222 (by decide) (by decide)).trans reg.weight⟩⟩,
    (sameReg 223 (by decide) le_rfl).trans reg.cumulative, done.raw⟩
  · exact (sameReg 217 (by decide) (by decide)).trans
      ((f 217 (by simp [mem_installWrites])).trans hd.num)
  · exact (sameReg 218 (by decide) (by decide)).trans
      ((f 218 (by simp [mem_installWrites])).trans hd.den)

#print axioms install_run
#print axioms pack_run
end CVPRelease.WeightJoin
