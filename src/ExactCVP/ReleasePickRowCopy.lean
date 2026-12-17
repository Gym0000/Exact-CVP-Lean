import ExactCVP.ReleasePickRowCell

/-! The copy visits columns in decreasing order, including an immediate exit at width zero. -/

namespace CVPRelease.PickRow

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

variable {W : Window} {src dst len left vec n k N table : ℕ} {m : Memory} {y : Fin len → ℤ}

/-- The exact indirect loads of the last part of the prefix. -/
def rowReads (src : ℕ) (y : Fin len → ℤ) : (l : ℕ) → l ≤ len → Ticket.Reads
  | 0, _ => []
  | j+1, h => (src+j, y ⟨j,h⟩) :: rowReads src y j (Nat.le_of_succ_le h)

theorem rowReads_addresses (src : ℕ) (y : Fin len → ℤ) (h : left ≤ len) :
    (rowReads src y left h).map Prod.fst = (List.range' src left).reverse := by
  induction left with
  | zero => rfl
  | succ j ih =>
    rw [rowReads, List.map_cons, ih, List.range'_concat, List.reverse_append]
    simp

theorem loop_path (b : Region W src dst len) (h : Copying src dst y left m)
    (fit : left ≤ len) (small : ∀ j, bits (y j) ≤ (W.env 0).width) :
    ∃ u, Ticket.Path W (copyWrites dst len) copyLoop m u (8*left+3) (rowReads src y left fit) ∧
      ∀ j : Fin len, u (dst+j.val) = y j := by
  have room := b.room
  have ctrl : ctl ∈ copyWrites dst len := mem_copy.mpr (.inl rfl)
  have lim := b.dstEnd
  induction left generalizing m with
  | zero =>
    have off : ¬ 0 < m 20 := by simp [h.count]
    have wide : bits (m 20) ≤ (W.env 0).width := by rw [h.count]; exact Nat.zero_le _
    exact ⟨_, Ticket.Path.finish (r := r[20]) off room ctrl wide, fun j =>
      (h.back b).done j (Nat.zero_le _)⟩
  | succ j ih =>
    have on : 0 < m 20 := by rw [h.count]; omega
    have wide : bits (m 20) ≤ (W.env 0).width := by rw [h.count]; exact address_word (by omega)
    let i : Fin len := ⟨j,fit⟩
    obtain ⟨v, stepPath, after⟩ := copy_cell b i h (small i)
    obtain ⟨u, tail, done⟩ := ih (after.back b) (Nat.le_of_succ_le fit)
    rw [show 8*(j+1)+3 = 1+5+2+(8*j+3) by omega]
    exact ⟨u, Ticket.Path.more (r := r[20]) on room ctrl wide
      (Lookup.widenPath stepPath (cell_sub i)) tail, done⟩

/-- Physical addresses, including an entire table of tightly packed records.
The cumulative array separately bounds the row index when n = k. -/
structure CopyLayout (W : Window) (table vec n k N : ℕ) : Prop where
  cut : k ≤ n
  tableHigh : 256 < table
  vecHigh : 256 < vec
  tableEnd : table + N*(n-k) ≤ W.hi
  vecEnd : vec+n ≤ W.hi
  count : N ≤ W.hi
  apart : Disjoint (rg (vec+k) (n-k)) (rg table (N*(n-k)))

def rowBase (table len : ℕ) (i : Fin N) := table + i.val * len

theorem row_range (table len : ℕ) (i : Fin N) :
    table ≤ rowBase table len i ∧ rowBase table len i + len ≤ table + N*len := by
  unfold rowBase
  rw [Nat.add_assoc, ← Nat.succ_mul]
  exact ⟨Nat.le_add_right .., Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _⟩

theorem CopyLayout.region (b : CopyLayout W table vec n k N) (i : Fin N) :
    Region W (rowBase table (n-k) i) (vec+k) (n-k) := by
  obtain ⟨low, hi⟩ := row_range table (n-k) i
  have hk := b.cut
  have top := b.vecEnd
  refine ⟨b.tableHigh.trans_le low, b.vecHigh.trans_le (Nat.le_add_right ..), hi.trans b.tableEnd,
    by omega, Finset.disjoint_left.mpr ?_⟩
  intro l hl hs
  rw [mem_rg] at hs
  exact Finset.disjoint_left.mp b.apart hl (mem_rg.mpr ⟨by omega, by omega⟩)

structure Pointers (m : Memory) (table vec n k : ℕ) : Prop where
  tablePtr : m 217 = (table : ℤ)
  dim : m 248 = (n : ℤ)
  vecPtr : m 250 = (vec : ℤ)
  cut : m 251 = (k : ℤ)

/-- Compute n−k first. Register 215 came from the picker and 217 points
to row zero. Neither an effective address nor a stride is supplied. -/
theorem row_path (b : CopyLayout W table vec n k N) (regs : Pointers m table vec n k)
    (i : Fin N) (idx : m 215 = (i.val : ℤ)) {v : Fin (n-k) → ℤ}
    (data : ∀ j : Fin (n-k), m (rowBase table (n-k) i + j.val) = v j) :
    ∃ u, Ticket.Path W (copyWrites (vec+k) (n-k)) (block rowOps) m u 5 [] ∧
      Copying (rowBase table (n-k) i) (vec+k) v (n-k) u := by
  have region := b.region i
  have hk := b.cut
  have safe : safeBlock W rowOps m := by
    have room := region.room
    have endV := b.vecEnd
    have endT := region.srcEnd
    unfold rowBase at endT
    have dim := address_word (w := W) (show n ≤ W.hi by omega)
    have cut := address_word (w := W) (show k ≤ W.hi by omega)
    have len := address_word (w := W) (show n-k ≤ W.hi by omega)
    have ptr := address_word (w := W) (show table ≤ W.hi by omega)
    have dst := address_word (w := W) (show vec ≤ W.hi by omega)
    have row := address_word (w := W) (i.isLt.le.trans b.count)
    have off := address_word (w := W) (show i.val*(n-k) ≤ W.hi by omega)
    have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
    simp [Nat.cast_sub hk] at dim cut len ptr dst row off
    simp [rowOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, regs.dim, regs.cut, regs.tablePtr,
      regs.vecPtr, idx]
    omega
  have wr : writesIn (copyWrites (vec+k) (n-k)) rowOps m := by
    simp [rowOps, writesIn, Named.Op.lower, writeAddress]
  have path := Ticket.Path.block rowOps safe wr
  refine ⟨_, path, ?_, ?_, ?_, ?_, fun j => (path.frame _ (region.readOnly j)).trans (data j),
    fun j hj => False.elim (j.isLt.not_ge hj)⟩
  all_goals simp [rowOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, regs.dim,
    regs.cut, regs.tablePtr, regs.vecPtr, idx, rowBase, Nat.cast_sub hk]

theorem copy_path (b : CopyLayout W table vec n k N) (regs : Pointers m table vec n k)
    (i : Fin N) (idx : m 215 = (i.val : ℤ)) {v : Fin (n-k) → ℤ}
    (data : ∀ j : Fin (n-k), m (rowBase table (n-k) i + j.val) = v j)
    (small : ∀ j, bits (v j) ≤ (W.env 0).width) :
    ∃ u, Ticket.Path W (copyWrites (vec+k) (n-k)) copyText m u (copyTicks (n-k))
        (rowReads (rowBase table (n-k) i) v (n-k) le_rfl) ∧
      WordsAt u (vec+k) (vw v) := by
  obtain ⟨w, f, init⟩ := row_path b regs i idx data
  obtain ⟨u, g, done⟩ := loop_path (b.region i) init le_rfl small
  exact ⟨u, f.seq g, CenterRAM.coord_fields.mpr done⟩

end CVPRelease.PickRow
