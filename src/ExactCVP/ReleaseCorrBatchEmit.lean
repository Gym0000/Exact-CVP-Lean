import ExactCVP.ReleaseCorrBatchLoad

/-! # Emission controlled by the physical return tag -/

namespace CVPRelease.CorrBatch

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt)

variable {W : Window} {p q cp n a k : ℕ} {u : Memory} {x : Fin n → ℤ}

theorem advance_runs (c : Cursors p k q a u) (dim : u 19 = ↑n)
    (room : 256 < W.hi) (hq : q+n ≤ W.hi) (ha : a.size ≤ W.width) :
    Runs W (block advanceOps) u 3 (rg 106 2 ∪ {112})
      (fun v => Cursors p k (q+n) (a+1) v ∧ v 112 = 0) := by
  have wq : addressBits q ≤ (W.env 0).width := address_word (by omega)
  have wn : addressBits n ≤ (W.env 0).width := address_word (by omega)
  have wa : addressBits a ≤ (W.env 0).width := data_word (z := ↑a) ha
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have safe : safeBlock W advanceOps u := by
    simp [advanceOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, c.dest, c.one, c.count, dim, wq, wn, wa, one, zero]
    omega
  have wr : writesIn (rg 106 2 ∪ {112}) advanceOps u := by
    simp [advanceOps, writesIn, lower, Op.writeAddress]
  refine Runs.block advanceOps safe wr ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [advanceOps, evalBlock, lower, Op.eval, Finsupp.update_apply,
      dim, c.one, c.left, c.source, c.dest, c.count]

theorem accept_runs (c : Cursors p k q a u) (dim : u 19 = ↑n) (point : u 24 = ↑cp)
    (lo : 258 ≤ q) (sep : q+n ≤ cp) (hi : cp+n ≤ W.hi)
    (ha : a.size ≤ W.width) (row : RowAt u cp x) (fit : ∀ i, bits (x i) ≤ W.width) :
    Runs W acceptText u (copyTicks n + 3) (emitSet q n)
      (fun v => Cursors p k (q+n) (a+1) v ∧ v 112 = 0 ∧ RowAt v q x) := by
  have lay : CopyLayout W ⟨24, by decide⟩ ⟨106, by decide⟩ cp q n :=
    ⟨by decide, by decide, by omega, lo, hi, by omega, .inr sep⟩
  refine (copy_runs lay ⟨c.one, point, c.dest, row⟩ dim fit).seq
    (j := 3) (F := rg 106 2 ∪ {112}) ?_
  intro v fr copied
  have cv := c.keep (v := v) (fun i _ _ => fr i (by rw [mem_copySet]; omega))
  have dn := (fr 19 (by rw [mem_copySet]; omega)).trans dim
  refine (advance_runs cv dn (W := W) (by omega) (by omega) ha).result ?_
  intro _ g next
  refine ⟨next.1, next.2, fun i => (g _ ?_).trans (copied i)⟩
  simp only [Finset.mem_union, mem_rg, Finset.mem_singleton]
  omega

theorem test_runs {z : ℤ} (tag : u 3 = z) (one : u 103 = 1)
    (room : 256 < W.hi) (wz : bits z ≤ (W.env 0).width) :
    Runs W (block testOps) u 1 {112} (fun v => v 112 = z+1) := by
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W testOps u := by
    simp [testOps, safeBlock, safeOp, lower, Op.instruction, operands, memoryAddresses,
      tag, one, w1, wz]
    omega
  have wr : writesIn {112} testOps u := by simp [testOps, writesIn, lower, Op.writeAddress]
  refine Runs.block testOps safe wr ?_
  simp [testOps, evalBlock, lower, Op.eval, tag, one]

/-- Exit and back transfers of the conditional are included in the
certificate. In the negative case even the next output row is framed. -/
theorem emit_runs {o : Option (Fin n → ℤ)}
    (c : Cursors p k q a u) (dim : u 19 = ↑n) (point : u 24 = ↑cp)
    (lo : 258 ≤ q) (sep : q+n ≤ cp) (hi : cp+n ≤ W.hi)
    (ha : a.size ≤ W.width) (tag : u 3 = if o = none then -1 else 0)
    (data : ∀ x, o = some x → RowAt u cp x)
    (fit : ∀ x, o = some x → ∀ i, bits (x i) ≤ W.width) :
    Runs W emitText u (emitTicks n) (emitSet q (o.toList.length*n)) (fun v =>
      Cursors p k (q+o.toList.length*n) (a+o.toList.length) v ∧ Rows v q o.toList) := by
  have room : 256 < W.hi := by omega
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wz : bits (if o = none then -1 else 0) ≤ (W.env 0).width := by
    split
    · exact w1
    · exact Nat.zero_le _
  have test := test_runs tag c.one room wz
  have sub : ({112} : Finset ℕ) ⊆ emitSet q (o.toList.length*n) := by
    simp [mem_emitSet]
  refine (test.mono sub le_rfl (next := fun v =>
    SameOutside {112} u v ∧ v 112 = (if o = none then -1 else 0) + 1)
    (fun _ fr e => ⟨fr, e⟩)).seq_same (j := 1 * (copyTicks n + 3 + 3) + 3) ?_
  rintro v _ ⟨fr, val⟩
  have cv := c.keep (v := v) (fun i _ _ => fr i (by simp; omega))
  have ctrl (len : ℕ) : ctl ∈ emitSet q len := mem_emitSet.mpr (.inl (.inl (.inr rfl)))
  cases o with
  | none =>
    simp only [Option.toList_none, List.length_nil, Nat.zero_mul, Nat.add_zero,
      ite_true, neg_add_cancel] at val ⊢
    have off : ¬0 < v 112 := by omega
    have wide : bits (v 112) ≤ (W.env 0).width := by rw [val]; exact Nat.zero_le _
    refine ⟨_, 3, Steps.whileDone off room wide, by omega, ⟨?_, Rows.nil _ _⟩,
      (SameOutside.refl _ _).update (ctrl 0) 1, prefixIn_whileDone off (ctrl 0)⟩
    exact cv.keep fun i _ _ => by
      rw [Finsupp.update_apply, ite_eq_right (show i ≠ ctl by change i ≠ 256; omega)]
  | some x =>
    simp only [Option.toList_some, List.length_cons, List.length_nil, Nat.one_mul,
      reduceCtorEq, ite_false, zero_add] at val ⊢
    have on : 0 < v 112 := by omega
    have wide : bits (v 112) ≤ (W.env 0).width := by rw [val]; exact w1
    have row : RowAt v cp x := fun i => (fr _ (by simp; omega)).trans (data x rfl i)
    obtain ⟨w, j, path, len, ⟨cw, zero, written⟩, frame, pre⟩ :=
      accept_runs cv ((fr 19 (by decide)).trans dim) ((fr 24 (by decide)).trans point)
        lo sep hi ha row (fit x rfl)
    have stop : w.update ctl 1 112 = 0 := by
      simp [show ctl = 256 from rfl, Finsupp.update_apply, zero]
    have off : ¬0 < w.update ctl 1 112 := by omega
    have last : bits (w.update ctl 1 112) ≤ (W.env 0).width := by
      rw [stop]
      exact Nat.zero_le _
    refine ⟨_, 1+j+2+3, Steps.whileMore on room wide path (Steps.whileDone off room last),
      by omega, ⟨?_, rows_cons.mpr ⟨?_, Rows.nil _ _⟩⟩,
      (frame.update (ctrl n) 1).update (ctrl n) 1,
      prefixIn_whileMore on (ctrl n) path pre (prefixIn_whileDone off (ctrl n))⟩
    · exact cw.keep fun i _ _ => by
        simp only [Finsupp.update_apply, ite_eq_right (show i ≠ ctl by change i ≠ 256; omega)]
    · intro i
      simp only [Finsupp.update_apply, ite_eq_right
        (show q+i.val ≠ ctl by change _ ≠ 256; omega), written i]

end CVPRelease.CorrBatch
#print axioms CVPRelease.CorrBatch.accept_runs
#print axioms CVPRelease.CorrBatch.emit_runs
