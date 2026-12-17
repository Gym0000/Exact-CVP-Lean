import ExactCVP.ReleaseVarianceRAMLayout

/-! # Indirect reads, four-factor products and physical gcd reduction -/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open LinftySVP.Random (bits_mul_le)

variable {k H p : ℕ} {W : Window} {m : Memory} {x : Data k} {a : Bases}

theorem addr_run (l : Layout W a k H p) (h : Input x a p m) (i : Fin k)
    (idx : m 211 = (i.val : ℤ)) :
    Runs W (block addrOps) m 3 temps (fun u =>
      u 24 = ((a.d+i.val : ℕ) : ℤ) ∧ u 25 = ((a.e+i.val : ℕ) : ℤ) ∧
      u 26 = ((a.delta+i.val : ℕ) : ℤ)) := by
  refine Runs.block addrOps ?_ ?_ ⟨?_, ?_, ?_⟩
  · have room := l.room
    have bd := CenterRAM.addrWord (W := W) ((Nat.le_add_right ..).trans l.dEnd)
    have be := CenterRAM.addrWord (W := W) ((Nat.le_add_right ..).trans l.eEnd)
    have bs := CenterRAM.addrWord (W := W) ((Nat.le_add_right ..).trans l.deltaEnd)
    have bi := CenterRAM.addrWord (W := W) (i.isLt.le.trans l.cut)
    simp [addrOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, h.dp, h.ep, h.deltaPtr, idx]
    omega
  · simp [addrOps, writesIn, Named.Op.lower, writeAddress]
  all_goals simp [addrOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    h.dp, h.ep, h.deltaPtr, idx]

theorem product_bits {a b c d : ℤ}
    (ha : bits a ≤ H) (hb : bits b ≤ H) (hc : bits c ≤ H) (hd : bits d ≤ H) :
    bits (a*b) ≤ rawWidth H ∧ bits (a*b*c) ≤ rawWidth H ∧ bits (a*b*c*d) ≤ rawWidth H := by
  have := bits_mul_le a b
  have := bits_mul_le (a*b) c
  have := bits_mul_le (a*b*c) d
  unfold rawWidth
  omega

theorem num_run {z d D : ℤ} {ptr : ℕ} (room : 256 < W.hi) (top : ptr < W.hi)
    (wide : rawWidth H ≤ (W.env 0).width) (reg : m 24 = (ptr : ℤ))
    (num : m 204 = z) (scale : m 203 = D) (read : m ptr = d)
    (hz : bits z ≤ H) (hd : bits d ≤ H) (hD : bits D ≤ H) :
    Runs W (block numOps) m 4 {20} (fun u => u 20 = z*d*D*D) := by
  apply Runs.block numOps
  · have bp := CenterRAM.addrWord top.le
    obtain ⟨hx, hy, _⟩ := product_bits hz hd hD hD
    have small : H ≤ rawWidth H := by unfold rawWidth; omega
    simp [numOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, reg, num, scale, read]
    omega
  · simp [numOps, writesIn, Named.Op.lower, writeAddress]
  · simp [numOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, reg, num, scale, read]

theorem den_run {z e s : ℤ} {ep sp : ℕ} (room : 256 < W.hi)
    (lo : 256 < ep) (top : ep < W.hi) (lim : sp < W.hi)
    (wide : rawWidth H ≤ (W.env 0).width) (re : m 25 = (ep : ℤ)) (rs : m 26 = (sp : ℤ))
    (den : m 205 = z) (readE : m ep = e) (readS : m sp = s)
    (hz : bits z ≤ H) (he : bits e ≤ H) (hs : bits s ≤ H) :
    Runs W (block denOps) m 5 {21, 23} (fun u => u 21 = z*s*s*e) := by
  have sep : ∀ {j : ℕ}, j ≤ 256 → ep ≠ j := by intros; omega
  apply Runs.block denOps
  · have bp := CenterRAM.addrWord top.le
    have bs := CenterRAM.addrWord lim.le
    obtain ⟨hx, hy, _⟩ := product_bits hz hs hs he
    have small : H ≤ rawWidth H := by unfold rawWidth; omega
    simp (disch := decide) [denOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      operands, memoryAddresses, Finsupp.update_apply, re, rs, den, readE, readS, sep]
    omega
  · simp [denOps, writesIn, Named.Op.lower, writeAddress]
  · simp (disch := decide) [denOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      re, rs, den, readE, readS, sep]

theorem raw_run (l : Layout W a k H p) (h : Input x a p m) (fit : x.fieldBits ≤ H)
    (i : Fin k) (idx : m 211 = (i.val : ℤ)) :
    Runs W raw m 12 temps (fun u => u 20 = x.num i ∧ u 21 = x.den i) := by
  obtain ⟨⟨hn, hq⟩, hd, all⟩ := x.fits.mp fit
  obtain ⟨di, ei, si⟩ := all i
  have wide : rawWidth H ≤ (W.env 0).width := (Nat.le_add_right ..).trans l.raw
  apply (addr_run l h i idx).seq_same (j := 4+5)
  rintro u fr ⟨pd, pe, ps⟩
  have h' := h.frame l.toSeparate (fr.mono (temp_sub ..))
  have first := num_run l.room (Nat.add_lt_add_left i.isLt a.d |>.trans_le l.dEnd)
    wide pd h'.num h'.scale (h'.ds i) hn di hd
  have last := first.seq (j := 5) (F := {21, 23}) (next := fun v =>
      v 20 = x.num i ∧ v 21 = x.den i) (by
    intro v fr' part
    have hv := h'.frame l.toSeparate
      (fr'.mono ((show ({20} : Finset ℕ) ⊆ temps by simp).trans (temp_sub ..)))
    have second := den_run l.room (l.eHigh.trans_le (Nat.le_add_right ..))
      ((Nat.add_lt_add_left i.isLt a.e).trans_le l.eEnd)
      ((Nat.add_lt_add_left i.isLt a.delta).trans_le l.deltaEnd) wide
      ((fr' 25 (by decide)).trans pe) ((fr' 26 (by decide)).trans ps) hv.den
      (hv.es i) (hv.deltas i) hq ei si
    exact second.result fun _ f out => ⟨(f 20 (by decide)).trans part, out⟩)
  exact last.mono (by simp [Finset.insert_subset_iff]) le_rfl (fun _ _ r => r)

/-- The reduction call supplies both canonical words and their size bounds.
No size of a reduced field is needed on entry. -/
theorem reduce_run (l : Layout W a k H p) (h : Input x a p m) (fit : x.fieldBits ≤ H)
    (i : Fin k) (idx : m 211 = (i.val : ℤ)) :
    Runs W reduceText m (reduceTicks H) temps (fun u =>
      u 20 = (x.q i).num ∧ u 21 = ((x.q i).den : ℤ) ∧ ratBits (x.q i) ≤ rawWidth H) := by
  obtain ⟨⟨hn, hq⟩, hd, all⟩ := x.fits.mp fit
  obtain ⟨di, ei, si⟩ := all i
  unfold reduceText reduceTicks
  apply (raw_run l h fit i idx).seq_same
  rintro u _ ⟨num, den⟩
  obtain ⟨v, t, path, ticks, vn, vd, bn, bd⟩ := RSA.RAM.Lib.Scalar.normCore_run
    (x.num i) (x.den i) (rawWidth H) num den l.room
    (product_bits hn di hd hd).2.2 (product_bits hq si si ei).2.2
    (by unfold rawWidth; omega) ((Nat.le_add_right ..).trans l.raw)
  rw [vn] at bn
  rw [vd] at bd
  rw [CenterRAM.normalize_eq, Data.q_eq]
  exact ⟨v, t, path.steps, ticks, ⟨vn, vd, ScalarBounds.ratBits_le.mpr ⟨bn, bd⟩⟩,
    path.frame, path.prefixIn⟩

#print axioms reduceText
#print axioms raw_run
#print axioms reduce_run

end CVPRelease.VarianceRAM
