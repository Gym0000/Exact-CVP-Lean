import ExactCVP.ReleaseTrimRAMDecode

/-! Proof of the signed load and dense store. Only the current destination
can change outside the bank during this entire block. -/
namespace CVPRelease.TrimRAM
open LinftySVP.Algorithm.Structured (SameOutside Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm (Memory bits addressBits Program State run bits_add_bound bits_mul_bound bits_sub_bound)

variable {W : Window} {s y : Memory} {c : Params} {u w k : ℕ} {f : Fin u → ℤ}
variable {src dst n : ℕ} {Z : IntTable u n} {is : List (Fin u)}

theorem copy_word_exact (l : TableLayout W c src dst u n w) (rows : Rows src dst Z s)
    (fit : FitsTable w Z) (a : ℕ) (j : Fin u) (r : Fin n) (ha : a < u*n) (hk : k < u*n)
    (one : s 20 = 1) (left : s 51 = ((k+1 : ℕ) : ℤ))
    (off : s 52 = (a : ℤ)) (id : s 53 = (j.val : ℤ)) (col : s 54 = (r.val : ℤ)) :
    ∃ y, ExactRun W (block copyOps) s y 7 {51, 52, 53, dst+a} ∧
      y 51 = (k : ℤ) ∧ y (dst+a) = Z j r := by
  have hi := l.srcEnd
  have lo := l.srcHigh
  have last := l.dstEnd
  have out := l.dstHigh
  have bound := Edge.flat_bound j r
  have wj : addressBits j.val ≤ (W.env 0).width := address_word (j.isLt.le.trans l.count)
  have wr : addressBits r.val ≤ (W.env 0).width := address_word (by omega)
  have wa : addressBits a ≤ (W.env 0).width := address_word (by omega)
  have wp : addressBits src ≤ (W.env 0).width := address_word (by omega)
  have wd : addressBits dst ≤ (W.env 0).width := address_word (by omega)
  have wk : bits ((k : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have wx : bits ((j.val : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have wy : bits ((src : ℤ)+j.val*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by omega)
  have wz : bits ((src : ℤ)+j.val*n+r.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
    exact address_word (by omega)
  have wo : bits ((dst : ℤ)+a) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have eff : ((src : ℤ)+j.val*n+r.val).toNat = src+j.val*n+r.val := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, Int.toNat_natCast]
  have addr : ((dst : ℤ)+a).toNat = dst+a := by omega
  have ne : src+j.val*n+r.val ≠ 53 := by omega
  have ne' : 51 ≠ dst+a := by omega
  have data : bits (Z j r) ≤ (W.env 0).width := (fit j r).trans (by have := l.words; omega)
  have safe : safeBlock W copyOps s := by
    simp [copyOps, safeBlock, safeOp, lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, id, rows.stride, rows.source, col, eff, ne,
      rows.data j r, rows.dest, off, left, one, addr, wj, l.stride_word, wx, wy, wz, wr, wa,
      wp, wd, wk, wo, data, l.one]
    omega
  have writes : writesIn {51,52,53,dst+a} copyOps s := by
    simp [copyOps, writesIn, lower, Op.writeAddress, Op.eval, Finsupp.update_apply,
      rows.dest, off, addr]
  have path := ExactRun.ofBlock _ safe writes
  refine ⟨_, path, ?_, ?_⟩ <;>
    simp [copyOps, evalBlock, lower, Op.eval, Finsupp.update_apply, id, rows.stride, rows.source,
      col, eff, ne, rows.data j r, rows.dest, off, left, one, addr, ne']

theorem copy_step (l : TableLayout W c src dst u n w) (fit : FitsTable w Z)
    (hk : k < is.length*n) (h : Copying c src dst Z is (k+1) s) :
    ∃ y, ExactRun W copyBody s y 13 (gatherWrites dst (is.length*n)) ∧
      Copying c src dst Z is k y := by
  let i : Fin (is.length*n) := ⟨is.length*n-(k+1), by omega⟩
  have idx : i.val + (k+1) = is.length*n := by dsimp [i]; omega
  obtain ⟨m, rd, d⟩ := decode_exact l h i idx
  have le := Nat.mul_le_mul_right n h.input.le
  obtain ⟨y, wr, rem, stored⟩ := copy_word_exact l d.cursor.input.rows fit i.val
    (is.get i.divNat) i.modNat (i.isLt.trans_le le) (hk.trans_le le)
    d.cursor.input.one d.cursor.rem d.offset d.id d.col
  have sub : ({51,52,53,dst+i.val} : Finset ℕ) ⊆ gatherWrites dst (is.length*n) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [mem_gatherWrites]
    omega
  have body := (rd.enlarge Finset.subset_union_left).seq (wr.enlarge sub)
  have := l.dstHigh
  refine ⟨y, body, h.input.keep l body.frame,
    (wr.frame 50 (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans d.cursor.size,
    rem, ?_⟩
  intro j hj
  by_cases eq : j.val = i.val
  · obtain rfl := Fin.ext eq
    exact stored
  · exact (wr.frame (dst+j.val) (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans
      (d.cursor.written j (by omega))

theorem gather_exact (l : TableLayout W c src dst u n w) (fit : FitsTable w Z)
    (h : CopyInput c src dst Z is s) :
    ∃ y, ExactRun W gatherText s y (gatherTicks is.length n) (gatherWrites dst (is.length*n)) ∧
      TableAt y dst (fun i => Z (is.get i)) ∧ y ctl = 1 := by
  obtain ⟨m, init, start⟩ := init_copy_exact l h
  have ctrl : ctl ∈ gatherWrites dst (is.length*n) :=
    Finset.mem_union_left _ (by decide : ctl ∈ copyRegs)
  have count : is.length*n ≤ W.hi := (Nat.le_add_left ..).trans (h.end_le l)
  obtain ⟨y, loop, done, control⟩ := ExactRun.countdown (r := 51) (b := copyBody)
    (I := Copying c src dst Z is) (ticks := 13) l.room ctrl count
    (fun _ _ v => v.rem) (fun _ _ v => v.control l) (fun _ _ lt v => copy_step l fit lt v) start
  exact ⟨y, (init.enlarge Finset.subset_union_left).seq loop,
    Edge.tableAt_iff_flat.mpr (fun i => done.written i i.isLt), control⟩

#print axioms copy_word_exact
#print axioms gather_exact
end CVPRelease.TrimRAM
