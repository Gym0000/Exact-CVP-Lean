import ExactCVP.ReleaseSlotsCore

/-! Exact paths for straight-line code. In particular, no width for a
successor of a key, an encoded pair, or a key-sized address is required. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Slots

variable {w : Window} {u src dst out k j a p c : ℕ} {f : Fin u → ℕ}
variable {m : Memory} {ys : List (Fin u)} {i : Fin u}

def startup : Finset ℕ := insert 26 (insert 28 Radix.motion)

theorem startup_sub : startup ⊆ regs := by
  simp [startup, Finset.insert_subset_iff, regs, Radix.auxRegs]

theorem setup_exact (room : 256 < w.hi) (hu : u ≤ w.hi) (rows : m 202 = (u : ℤ)) :
    Exact w (block setup) m 5 startup
      (fun s => Groups.Position 0 u s ∧ s 26 = 0 ∧ s 28 = 0) := by
  have wu : addressBits u ≤ (w.env 0).width := address_word hu
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  apply Exact.block
  · simp [setup, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, rows, wu, w1, show bits (0 : ℤ) = 0 from rfl]
    omega
  · simp [setup, writesIn, Named.Op.lower, Op.writeAddress, startup, Radix.motion]
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      simp [setup, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, rows]

theorem fetch_exact (lay : Layout w src dst out f) (len : ys.length = u)
    (data : Groups.Input m src dst out f ys) (hk : k < ys.length) (idx : m 20 = (k : ℤ)) :
    Exact w (block fetch) m 4 (rg 24 2)
      (fun s => s 24 = (ys[k].val : ℤ) ∧ s 25 = (f ys[k] : ℤ)) := by
  have bound := lay.destEnd
  have low := lay.destHigh
  have high := lay.sourceHigh
  have stop := lay.sourceEnd
  have id := Radix.ids_iff.mpr data.ids k hk
  have key := data.keys ys[k]
  have ptr : ((dst : ℤ)+(k : ℤ)).toNat = dst+k := by omega
  have other (x : ℕ) (hx : x ≤ 256) : src+ys[k].val ≠ x := by omega
  have addr : ((src : ℤ)+(ys[k].val : ℤ)).toNat = src+ys[k].val := by omega
  have diff : dst+k ≠ 24 := by omega
  have wd : addressBits dst ≤ (w.env 0).width := address_word (by omega)
  have wk : addressBits k ≤ (w.env 0).width := address_word (by omega)
  have ws : addressBits src ≤ (w.env 0).width := address_word (by omega)
  have wi : addressBits ys[k].val ≤ (w.env 0).width := address_word (by omega)
  have wf : addressBits (f ys[k]) ≤ (w.env 0).width := lay.keyWidth _
  have wa : bits ((dst : ℤ)+(k : ℤ)) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := dst+k) (by omega)
  have wb : bits ((src : ℤ)+(ys[k].val : ℤ)) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := src+ys[k].val) (by omega)
  apply Exact.block
  · simp [fetch, Groups.fetch, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, data.dest, data.source, idx, ptr, addr,
      diff, other, id, key, wd, wk, ws, wi, wf, wa, wb]
    omega
  · simp [fetch, Groups.fetch, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [fetch, Groups.fetch, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, data.dest,
      data.source, idx, ptr, addr, diff, other, id, key]

theorem gap_bit (p c : ℕ) :
    ((c : ℤ) - p) / ((c : ℤ) - p) = if p = c then 0 else 1 := by
  split
  · next eq => simp [eq]
  · next ne => exact Int.ediv_self (by omega)

theorem changeKey_exact (room : 256 < w.hi) (wc : c.size ≤ (w.env 0).width)
    (le : p ≤ c) (prev : m 26 = (p : ℤ)) (key : m 25 = (c : ℤ)) :
    Exact w (block changeKey) m 3 (rg 26 2)
      (fun s => s 26 = (c : ℤ) ∧ s 27 = if p = c then 0 else 1) := by
  have word : addressBits c ≤ (w.env 0).width := wc
  have wp : addressBits p ≤ (w.env 0).width := (Nat.size_le_size le).trans wc
  have wg : bits ((c : ℤ)-(p : ℤ)) ≤ (w.env 0).width := by
    rw [← Int.natCast_sub le]
    exact (Nat.size_le_size (Nat.sub_le c p)).trans wc
  apply Exact.block
  · simp [changeKey, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, key, prev, word, wp, wg]
    omega
  · simp [changeKey, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [changeKey, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, key, prev, gap_bit]

theorem selectStart_exact (room : 256 < w.hi) (hk : k < w.hi) (ha : a ≤ k)
    (idx : m 20 = (k : ℤ)) (start : m 28 = (a : ℤ))
    (flag : m 27 = if p = c then 0 else 1) :
    Exact w (block selectStart) m 3 (rg 28 2)
      (fun s => s 28 = ((if p = c then a else k : ℕ) : ℤ)) := by
  have wk : addressBits k ≤ (w.env 0).width := address_word hk.le
  have wa : addressBits a ≤ (w.env 0).width := address_word (ha.trans hk.le)
  have wd : bits ((k : ℤ)-(a : ℤ)) ≤ (w.env 0).width := by
    rw [← Int.natCast_sub ha]
    exact address_word (by omega)
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have w0 : bits (0 : ℤ) = 0 := rfl
  apply Exact.block
  · by_cases eq : p = c <;>
      simp [selectStart, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
        memoryAddresses, operands, Finsupp.update_apply, flag, idx, start, eq, wk, wa, wd, w1, w0]
      <;> omega
  · simp [selectStart, writesIn, Named.Op.lower, Op.writeAddress]
  · by_cases eq : p = c <;>
      simp [selectStart, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        flag, idx, start, eq]

theorem put_exact (high : 256 < out) (space : out+u ≤ w.hi) (ha : a < u)
    (ptr : m 207 = (out : ℤ)) (id : m 24 = (i.val : ℤ)) (start : m 28 = (a : ℤ)) :
    Exact w (block put) m 2 ({24, out+i.val} : Finset ℕ)
      (fun s => s (out+i.val) = (a : ℤ)) := by
  have wo : addressBits out ≤ (w.env 0).width := address_word (by omega)
  have wi : addressBits i.val ≤ (w.env 0).width := address_word (by omega)
  have wa : addressBits a ≤ (w.env 0).width := address_word (by omega)
  have wp : bits ((out : ℤ)+(i.val : ℤ)) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := out+i.val) (by omega)
  have addr : ((out : ℤ)+(i.val : ℤ)).toNat = out+i.val := by omega
  apply Exact.block
  · simp [put, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, ptr, id, start, wo, wi, wa, wp, addr]
    omega
  · simp [put, writesIn, Named.Op.lower, Op.writeAddress, Op.eval, Finsupp.update_apply,
      ptr, id, addr]
  · simp [put, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, ptr, id, start, addr]

theorem next_exact (room : 256 < w.hi) (hk : k < w.hi) (hj : j < w.hi)
    (pos : Groups.Position k (j+1) m) :
    Exact w (block Radix.nextOps) m 2 Radix.motion (Groups.Position (k+1) j) := by
  have wk : addressBits k ≤ (w.env 0).width := address_word hk.le
  have wj : bits ((j : ℤ)+1) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := j+1) hj
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  apply Exact.block
  · simp [Radix.nextOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, pos.idx, pos.rem, pos.unit, wk, wj, w1]
    omega
  · simp [Radix.nextOps, writesIn, Named.Op.lower, Op.writeAddress, Radix.motion]
  · constructor <;> simp [Radix.nextOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      pos.idx, pos.rem, pos.unit]

end CVPRelease.Slots
