import ExactCVP.ReleaseWarmTargetsCode

/-! # Physical initialization, indirect reads, signed products and subtraction -/

namespace CVPRelease.WarmTargets

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, addressBits → addrBits
open LinftySVP.Algorithm.Structured.Op renaming instruction → instrOf, eval → evalOp,
  writeAddress → writtenAt

variable {W : Window} {s : Mem} {p n k b : ℕ} {x y d : ℤ} {q a : ℚ}

theorem env_width (W : Window) : W.width ≤ (W.env 0).width := by
  simp [Window.env]
  omega

theorem one_width (W : Window) : 1 ≤ (W.env 0).width := Writer.word_one W

theorem Fits.addr (h : Fits b q) : addrBits q.den ≤ b := h.2

theorem seed_trace (room : 256 < W.hi) (endTape : p+n ≤ W.hi) (args : TapeRAM.Args s p n) :
    ∃ z, Trace W temps (block seedOps) s z 5 ∧
      z 20 = 0 ∧ z 21 = 1 ∧ z 25 = 1 ∧ z 26 = (p : ℤ) ∧ z 27 = (n : ℤ) := by
  have wp : addrBits p ≤ (W.env 0).width := address_word (by omega)
  have wn : addrBits n ≤ (W.env 0).width := address_word (by omega)
  refine ⟨_, Writer.block_trace seedOps ?_ ?_, ?_⟩
  · simp [seedOps, safeBlock, safeOp, Named.Op.lower, instrOf, memoryAddresses,
      operands, evalOp, Finsupp.update_apply, args.base, args.len, wp, wn, one_width]
    omega
  · simp [seedOps, writesIn, Named.Op.lower, writtenAt]
  · simp [seedOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, args.base, args.len]

theorem fetch_trace (r : Fin 256) (hr : 200 ≤ r.val)
    (lo : 257 < p) (hi : p+2 ≤ W.hi) (ptr : s r.val = (p : ℤ)) (one : s 25 = 1)
    (src : PairAt s p q) (wide : Fits (W.env 0).width q) :
    ∃ z, Trace W {22,23,r.val} (block (fetch r)) s z 4 ∧
      z 22 = q.num ∧ z 23 = (q.den : ℤ) ∧ z r.val = ((p+2 : ℕ) : ℤ) := by
  have wp : addrBits p ≤ (W.env 0).width := address_word (by omega)
  have wp1 : wordBits ((p : ℤ)+1) ≤ (W.env 0).width := by
    exact_mod_cast address_word (w := W) (i := p+1) (by omega)
  have rp : r.val ≠ p+1 := by omega
  have r22 : r.val ≠ 22 := by omega
  have r23 : r.val ≠ 23 := by omega
  have r25 : 25 ≠ r.val := by omega
  have p22 : p+1 ≠ 22 := by omega
  have inc : ((p : ℤ)+1).toNat = p+1 := by omega
  refine ⟨_, Writer.block_trace (fetch r) ?_ ?_, ?_⟩
  · simp [fetch, safeBlock, safeOp, Named.Op.lower, instrOf, memoryAddresses,
      operands, evalOp, Finsupp.update_apply, one, ptr, wp, wp1, src.num, src.den, wide.1,
      wide.addr, r22, r23, r25, Ne.symm rp, p22, inc, one_width]
    omega
  · simp [fetch, writesIn, Named.Op.lower, writtenAt]
  · simp [fetch, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, one, ptr,
      src.num, src.den, r22, r23, r25, Ne.symm rp, p22, inc, Ne.symm r22, Ne.symm r23]
    omega

theorem bit_trace {t : Bool} (lo : 257 < p) (hi : p < W.hi) (hk : k+1 ≤ W.hi)
    (ptr : s 26 = (p : ℤ)) (count : s 27 = ((k+1 : ℕ) : ℤ)) (one : s 25 = 1)
    (src : s p = Pilot.B.tag t) :
    ∃ z, Trace W {24,26,27} (block bitOps) s z 4 ∧
      z 24 = Pilot.B.tag t - 1 ∧ z 26 = ((p+1 : ℕ) : ℤ) ∧ z 27 = (k : ℤ) := by
  have wp : addrBits p ≤ (W.env 0).width := address_word hi.le
  have wk : wordBits (s 27) ≤ (W.env 0).width := by rw [count]; exact address_word hk
  refine ⟨_, Writer.block_trace bitOps ?_ ?_, ?_⟩
  · simp [bitOps, safeBlock, safeOp, Named.Op.lower, instrOf, memoryAddresses,
      operands, evalOp, Finsupp.update_apply, one, ptr, src, wp, wk, one_width,
      Writer.word_tag]
    omega
  · simp [bitOps, writesIn, Named.Op.lower, writtenAt]
  · simp [bitOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, one, ptr, count, src]

theorem cross_trace (room : 256 < W.hi) (wide : accBits (k+1) b ≤ (W.env 0).width)
    (h : Acc b k a x y) (f : Fits b q) (hd : wordBits d ≤ 1)
    (sx : s 20 = x) (sy : s 21 = y) (sn : s 22 = q.num) (sd : s 23 = (q.den : ℤ))
    (digit : s 24 = d) :
    ∃ z, Trace W {20,21,22} (block crossOps) s z 5 ∧
      Acc b (k+1) (a + q * (d : ℚ)) (z 20) (z 21) := by
  obtain ⟨digitMul, right, left, _⟩ := products h f hd
  rw [acc_succ] at wide
  obtain ⟨num, den⟩ := f
  have ax := h.num
  have denBits : addrBits q.den ≤ b := den
  have ay := h.den
  refine ⟨_, Writer.block_trace crossOps ?_ ?_, ?_⟩
  · simp [crossOps, safeBlock, safeOp, Named.Op.lower, instrOf, memoryAddresses,
      operands, evalOp, Finsupp.update_apply, sx, sy, sn, sd, digit]
    omega
  · simp [crossOps, writesIn, Named.Op.lower, writtenAt]
  · simp [crossOps, evalBlock, Named.Op.lower, evalOp,
      Finsupp.update_apply, sx, sy, sn, sd, digit]
    exact accumulate h ⟨num, den⟩ hd

end CVPRelease.WarmTargets
