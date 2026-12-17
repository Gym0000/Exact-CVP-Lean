import ExactCVP.ReleasePackRowsRow

/-!
# Physical row selection and output

Each outer iteration has a smaller frame than the enclosing loop. In high
memory it can change only the selected key, regardless of the old word.
-/

namespace CVPRelease.PackRows

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)
open Split (IntTable)

variable {W : Window} {m : Memory} {src dst u d w : ℕ} {X : IntTable u d}

theorem open_exact (i : Fin u) (lay : Layout W src dst u d) (args : Args m src dst u d w)
    (unit : m 203 = 1) (count : m 20 = ((i.val+1 : ℕ) : ℤ)) :
    ∃ v, ExactRun W (block openOps) m v 5 rowWrites ∧
      v 20 = (i.val : ℤ) ∧ Cursor v d (src + i.val*d) 0 := by
  have room := lay.room
  have endRow := (lay.row i).2
  have total := lay.count
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have zero : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have wc : bits ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (by omega)
  have wd : addressBits d ≤ (W.env 0).width := address_word (by omega)
  have ws : addressBits src ≤ (W.env 0).width := address_word (by omega)
  have wp : bits ((i.val : ℤ) * d) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word (by omega)
  have safe : safeBlock W openOps m := by
    simp [openOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, unit, count, args.dim,
      args.source, one, zero, wc, wi, wd, ws, wp]
    omega
  have writes : writesIn rowWrites openOps m := by
    simp [openOps, writesIn, Named.Op.lower, Op.writeAddress, mem_row]
  refine ⟨_, ExactRun.ofBlock openOps safe writes, ?_, ⟨?_, ?_, ?_⟩⟩ <;>
    simp [openOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      unit, count, args.dim, args.source]

theorem store_exact {a : ℕ} (i : Fin u) (lay : Layout W src dst u d)
    (dest : m 200 = (dst : ℤ)) (index : m 20 = (i.val : ℤ)) (acc : m 25 = (a : ℤ))
    (width : a.size ≤ (W.env 0).width) :
    ∃ v, ExactRun W (block storeOps) m v 2 {24, dst+i.val} ∧
      v (dst+i.val) = (a : ℤ) := by
  have lo := lay.destHigh
  have hi := lay.destEnd
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (by omega)
  have wd : addressBits dst ≤ (W.env 0).width := address_word (by omega)
  have wa : addressBits a ≤ (W.env 0).width := width
  have wp : bits ((dst : ℤ) + i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have eff : ((dst : ℤ) + i.val).toNat = dst + i.val := by omega
  have safe : safeBlock W storeOps m := by
    simp [storeOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      operands, memoryAddresses, Finsupp.update_apply, index, dest, acc, wd, wi, wa, wp, eff]
    omega
  have writes : writesIn {24, dst+i.val} storeOps m := by
    simp [storeOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval, Finsupp.update_apply,
      index, dest, eff]
  refine ⟨_, ExactRun.ofBlock storeOps safe writes, ?_⟩
  simp [storeOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, index, dest, acc, eff]

def slotWrites (dst i : ℕ) := insert (dst+i) rowWrites

theorem slot_subset (dst : ℕ) (i : Fin u) : slotWrites dst i.val ⊆ rowWrites ∪ rg dst u :=
  Finset.insert_subset (Finset.mem_union_right _ (mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩))
    Finset.subset_union_left

theorem body_exact (i : Fin u) (lay : Layout W src dst u d)
    (input : Input src dst w X m) (ready : Ready m dst u d w)
    (count : m 20 = ((i.val+1 : ℕ) : ℤ)) (hx : Edge.FitsTable w X)
    (wide : wordWidth w d ≤ (W.env 0).width) :
    ∃ v, ExactRun W rowBody m v (bodyTicks d) (slotWrites dst i.val) ∧
      v 20 = (i.val : ℤ) ∧ v (dst+i.val) = (keys w X i : ℤ) := by
  obtain ⟨s, first, idx, cur⟩ := open_exact i lay input.args ready.one count
  have c : Constants s w :=
    ⟨(first.frame 21 (by decide)).trans ready.bias, (first.frame 22 (by decide)).trans ready.base,
     (first.frame 203 (by decide)).trans ready.one⟩
  obtain ⟨lo, hi⟩ := lay.row i
  have row : Edge.RowAt s (src + i.val*d) (X i) :=
    fun j => (first.frame _ (by rw [mem_row]; omega)).trans (input.table i j)
  obtain ⟨t, scan, done⟩ := row_exact lo hi (hx i) wide c row cur
  have index := (scan.frame 20 (by decide)).trans idx
  have dest := (scan.frame 200 (by decide)).trans
    ((first.frame 200 (by decide)).trans ready.dest)
  have wk : (key w (X i)).size ≤ (W.env 0).width :=
    (accum_width (hx i) le_rfl).trans (by unfold wordWidth at wide; omega)
  obtain ⟨v, put, val⟩ := store_exact i lay dest index done.acc wk
  have sub : rowWrites ⊆ slotWrites dst i.val := Finset.subset_insert _ _
  have sub' : innerWrites ⊆ rowWrites := Finset.subset_insert _ _
  have storeSub : ({24, dst+i.val} : Finset ℕ) ⊆ slotWrites dst i.val := by
    simp [slotWrites, Finset.insert_subset_iff, mem_row]
  have high := lay.destHigh
  have keep := put.frame 20 (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  exact ⟨v, (first.enlarge sub).seq ((scan.enlarge (sub'.trans sub)).seq (put.enlarge storeSub)),
    keep.trans index, val⟩

#print axioms body_exact

end CVPRelease.PackRows
