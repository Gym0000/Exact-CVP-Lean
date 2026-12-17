import ExactCVP.ReleasePivotScan

/-!
# Charged straight-line blocks of the reverse scan
-/

namespace CVPRelease.Pivot.Scan

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis (addressWidth)
open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion (Layout Ports)
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {w : Window} {n p : ℕ} {z : Fin n → ℤ} {l : Layout w (active z)}
    {m : LinftySVP.Algorithm.Memory}

theorem bank_room (l : Layout w (active z)) : ctl < w.hi := by
  have := l.matrixAbove
  have := l.room
  change 256 < _
  omega

theorem setup_run (h : Loaded l p m) :
    Runs w (block setup) m 3 (area l.vec (active z)) (Cursor l p n) := by
  have reg : 256 < w.hi := bank_room l
  have nw : LinftySVP.Algorithm.addressBits n ≤ (w.env 0).width := addressWidth h.room
  have ow : LinftySVP.Algorithm.bits (1 : ℤ) ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have zw : LinftySVP.Algorithm.bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have safe : safeBlock w setup m := by
    simp [setup, safeBlock, safeOp, Named.Op.lower, bank, LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, h.rank]
    omega
  have wr : writesIn (area l.vec (active z)) setup m := by
    simp [area, setup, writesIn, Named.Op.lower, bank, LinftySVP.Algorithm.Structured.Op.writeAddress]
  refine Runs.block setup safe wr ⟨h.keep (evalBlock_frame wr),?_,?_,?_,?_⟩
  · simp [setup, evalBlock, Named.Op.lower, bank, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, h.rank]
  · simp [setup, evalBlock, Named.Op.lower, bank, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply,
      Nat.sub_eq_zero_of_le (active_le z)]
  · simp [setup, evalBlock, Named.Op.lower, bank, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply]
  · intro i hi
    have := active_le z
    omega

theorem probe_trace (i : Fin n) (h : Cursor l p (i.val+1) m)
    (small : LinftySVP.Algorithm.bits (z i) ≤ (w.env 0).width) :
    let t := evalBlock probe m
    Build.Trace w {54,57,58,59} (block probe) m t 4 ∧
      t 54 = i.val ∧ t 58 = z i ∧ t 59 = z i * z i := by
  have reg : 256 < w.hi := bank_room l
  have sep := h.loaded.sep
  have above := h.loaded.above
  have := l.separate
  have := l.room
  have nw : LinftySVP.Algorithm.bits ((i.val : ℤ)+1) ≤ (w.env 0).width := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (addressWidth (w := w) (x := i.val+1) (by omega))
  have ow : LinftySVP.Algorithm.bits (1 : ℤ) ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have iw : LinftySVP.Algorithm.addressBits i.val ≤ (w.env 0).width := addressWidth (by omega)
  have pw : LinftySVP.Algorithm.addressBits p ≤ (w.env 0).width := addressWidth (by omega)
  have aw : LinftySVP.Algorithm.bits ((p : ℤ)+i.val) ≤ (w.env 0).width := by
    simpa only [Nat.cast_add] using (addressWidth (w := w) (x := p+i.val) (by omega))
  have addr : ((p : ℤ)+i.val).toNat = p+i.val := by rw [← Nat.cast_add, Int.toNat_natCast]
  have safe : safeBlock w probe m := by
    simp (disch := omega) [probe, safeBlock, safeOp, Named.Op.lower, bank, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, operands, memoryAddresses, Finsupp.update_apply, ite_eq_right,
      h.counter, h.one, h.loaded.ptr, addr, h.loaded.entry i]
    omega
  have wr : writesIn {54,57,58,59} probe m := by
    simp [probe, writesIn, Named.Op.lower, bank, LinftySVP.Algorithm.Structured.Op.writeAddress]
  refine ⟨⟨Steps.block _ safe,evalBlock_frame wr,prefixIn_block _ safe wr⟩,?_⟩
  simp (disch := omega) [probe, evalBlock, Named.Op.lower, bank, LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply, ite_eq_right, h.counter, h.one, h.loaded.ptr, addr, h.loaded.entry i]

theorem emit_trace {q r : ℕ} {x : ℤ} (base : m 51 = q) (used : m 55 = r)
    (one : m 56 = 1) (val : m 58 = x) (above : 257 < q) (room : q+r < w.hi)
    (small : LinftySVP.Algorithm.bits x ≤ (w.env 0).width) :
    let u := evalBlock emit m
    Build.Trace w {55,57,q+r} (block emit) m u 3 ∧
      u 55 = (r+1 : ℕ) ∧ u (q+r) = x := by
  have ow : LinftySVP.Algorithm.bits (1 : ℤ) ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have rwid : LinftySVP.Algorithm.addressBits r ≤ (w.env 0).width := addressWidth (by omega)
  have qw : LinftySVP.Algorithm.addressBits q ≤ (w.env 0).width := addressWidth (by omega)
  have aw : LinftySVP.Algorithm.bits ((q : ℤ)+r) ≤ (w.env 0).width := by
    simpa only [Nat.cast_add] using (addressWidth (w := w) room.le)
  have addr : ((q : ℤ)+r).toNat = q+r := by rw [← Nat.cast_add, Int.toNat_natCast]
  have safe : safeBlock w emit m := by
    simp (disch := omega) [emit, safeBlock, safeOp, Named.Op.lower, bank, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, operands, memoryAddresses, Finsupp.update_apply, ite_eq_right,
      base, used, one, val, addr]
    omega
  have wr : writesIn {55,57,q+r} emit m := by
    simp [emit, writesIn, Named.Op.lower, bank, LinftySVP.Algorithm.Structured.Op.writeAddress, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply,
      base, used, addr]
  refine ⟨⟨Steps.block _ safe,evalBlock_frame wr,prefixIn_block _ safe wr⟩,?_⟩
  simp (disch := omega) [emit, evalBlock, Named.Op.lower, bank, LinftySVP.Algorithm.Structured.Op.eval,
    Finsupp.update_apply, ite_eq_right, base, used, one, val, addr]

theorem finish_run (h : Cursor l p 0 m) :
    Runs w (block finish) m 2 {50} (Ports l (input z)) := by
  have reg : 256 < w.hi := bank_room l
  have rank : m 55 = active z := by simpa using h.used
  have aw : LinftySVP.Algorithm.addressBits (active z) ≤ (w.env 0).width := addressWidth
    ((active_le z).trans h.loaded.room)
  have zw : LinftySVP.Algorithm.bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have safe : safeBlock w finish m := by
    simp [finish, safeBlock, safeOp, Named.Op.lower, bank, LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, rank]
    omega
  have wr : writesIn {50} finish m := by
    simp [finish, writesIn, Named.Op.lower, bank, LinftySVP.Algorithm.Structured.Op.writeAddress]
  have keep := evalBlock_frame wr
  refine Runs.block finish safe wr ⟨?_,(keep 51 (by decide)).trans h.loaded.vec,
    (keep 52 (by decide)).trans h.loaded.mat,?_⟩
  · simp [finish, evalBlock, Named.Op.lower, bank, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply, rank]
  · intro i
    have := l.above
    exact (keep _ (by simp; omega)).trans (h.written i (by simp))

#print axioms setup_run
#print axioms probe_trace
#print axioms emit_trace
#print axioms finish_run

end CVPRelease.Pivot.Scan
