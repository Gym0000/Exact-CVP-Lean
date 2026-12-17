import ExactCVP.ReleaseAuxRowsCode

/-! # Buffer layout and preservation of the packed chart -/

namespace CVPRelease.AuxRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber (Maps)
open EndLeaf (Request)
open GramRebase (Represents cache)
open ShearRAM (rowLen batchText batchTicks batchWrites)

variable {n d r c j J src F w : ℕ} {u v : Memory} {C : LevelReuse.Cache n} {hk : c ≤ n}

theorem dst_le : dst n F ≤ next n c F := Nat.le_add_right ..

theorem matrix_layout (hd : d = 0) (high : 257 < F) :
    ShearMatrixRAM.Layout (request d r J F) (window (15*d+r) c J F w) := by
  have empty : ∀ a : ℕ, rg a (request d r J F).area = ∅ := by
    intro a
    rw [area_zero hd]
    ext
    simp
  have top : F+(15*d+r)*(15*d+r)+(15*d+r) ≤ next (15*d+r) c F := dst_le
  constructor
  · exact lt_trans (by decide) high
  · exact lt_trans (by decide) high
  · change 256 < F+_
    omega
  · change 256 < dst (15*d+r) F
    unfold dst
    omega
  · rw [area_zero hd]
    change F+0 ≤ next (15*d+r) c F
    omega
  · exact (Nat.le_add_right ..).trans top
  · exact top
  · rw [area_zero hd, Nat.add_zero]
    exact top
  · rw [empty]
    simp
  · apply Finset.disjoint_left.mpr
    intro i hi lo
    rw [mem_rg] at hi lo
    exact (Nat.not_lt_of_le lo.1) hi.2
  · rw [empty]
    simp
  · rw [empty]
    simp
  · exact Nat.le_add_right ..

theorem Packed.layout (h : Packed C hk src F u) :
    ShearRAM.BatchLayout (window n c J F w) (ptr n c src F) n c := by
  have low : F ≤ dst n F := by unfold dst; omega
  have last := h.room.trans low
  have top : dst n F ≤ next n c F := dst_le
  have line : src+c*n ≤ dst n F := (Nat.le_add_right ..).trans last
  exact ⟨⟨h.high, line.trans top, .inl line⟩,
    ⟨h.high.trans_le (Nat.le_add_right ..), last.trans top, .inl last⟩,
    ⟨h.front, (Nat.le_add_right ..).trans top, .inl (Nat.le_add_right ..)⟩,
    h.front.trans_le low, le_rfl⟩

theorem Packed.keep (h : Packed C hk src F u)
    (old : ∀ i, 257 ≤ i → i < F → v i = u i) : Packed C hk src F v := by
  have := h.high
  have := h.room
  refine ⟨h.high, h.room, fun i => (old _ (by omega) ?_).trans (h.lines i),
    fun i => (old _ (by omega) ?_).trans (h.targets i)⟩
  · have hi := i.isLt
    simp only [ShearRAM.matrix_length] at hi
    omega
  · have hi := i.isLt
    simp only [vw, List.length_ofFn] at hi
    omega

theorem Input.keep (h : Input C hk j src F u)
    (regs : ∀ i, 102 ≤ i → i ≤ 156 → v i = u i)
    (old : ∀ i, 257 ≤ i → i < F → v i = u i) : Input C hk j src F v :=
  ⟨h.toPacked.keep old, (regs _ le_rfl (by decide)).trans h.level,
    (regs _ (by decide) (by decide)).trans h.free,
    (regs _ (by decide) (by decide)).trans h.rank,
    (regs _ (by decide) (by decide)).trans h.base,
    (regs _ (by decide) le_rfl).trans h.cut⟩

theorem Input.setup (h : Input C hk j src F u) (fr : SameOutside (rg 210 7) u v) :
    Input C hk j src F v :=
  h.keep (fun i _ hi => fr _ (by rw [mem_rg]; omega))
    (fun i lo _ => fr _ (by rw [mem_rg]; omega))

theorem Input.matrix (h : Input C hk j src F u) (hd : d = 0)
    (fr : SameOutside (ShearMatrixRAM.writes (request d r J F)) u v) :
    Input C hk j src F v := by
  have l := matrix_layout (c := c) (w := 0) (J := J) (r := r) hd h.front
  refine h.keep (fun i lo hi => fr _ (l.reg i (by omega) (by omega))) ?_
  intro i lo hi
  apply fr
  simp only [ShearMatrixRAM.writes, ShearMatrixRAM.mem_scratch, ShearMatrixRAM.buffers,
    Finset.mem_union, mem_rg, area_zero hd]
  simp only [request]
  omega

/-- The square supplied to the second call is the first call's output,
for every possible map in the empty rectangle. -/
theorem square {M : Maps (15*d) r} (hd : d = 0)
    (h : ShearMatrixRAM.Output (request d r J F) u) :
    WordsAt u F (zm (Shear.T M J)) := by
  rw [unique_map hd M (request d r J F).M]
  exact h.words.matrix

theorem tags (hd : d = 0) :
    Pilot.B.Tagged u F (List.ofFn (request d r J F).tape) := by
  intro i
  have hi : i.val < (request d r J F).area := by simpa only [List.length_ofFn] using i.isLt
  have := area_zero (r := r) (J := J) (F := F) hd
  omega

#print axioms matrix_layout
#print axioms Packed.layout
#print axioms Input.matrix
#print axioms square
#print axioms tags

end CVPRelease.AuxRows
