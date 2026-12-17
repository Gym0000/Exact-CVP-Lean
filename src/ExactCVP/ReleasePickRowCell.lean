import ExactCVP.ReleasePickRowSplit

/-! A single signed load and store, with a frame for that individual store. -/

namespace CVPRelease.PickRow

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

/-- The loop contracts use only the selected record. -/
structure Region (W : Window) (src dst len : ℕ) : Prop where
  srcHigh : 256 < src
  dstHigh : 256 < dst
  srcEnd : src+len ≤ W.hi
  dstEnd : dst+len ≤ W.hi
  separated : Disjoint (rg dst len) (rg src len)

structure Copying (src dst : ℕ) {len : ℕ} (y : Fin len → ℤ) (left : ℕ) (m : Memory) : Prop where
  count : m 20 = (left : ℤ)
  fromPtr : m 21 = (src : ℤ)
  toPtr : m 22 = (dst : ℤ)
  one : m 23 = 1
  data : ∀ j : Fin len, m (src+j.val) = y j
  done : ∀ j : Fin len, left ≤ j.val → m (dst+j.val) = y j

variable {W : Window} {src dst len left : ℕ} {m u : Memory} {y : Fin len → ℤ}

theorem Region.room (b : Region W src dst len) : 256 < W.hi := by
  have := b.dstHigh
  have := b.dstEnd
  omega

theorem Region.readOnly (b : Region W src dst len) (j : Fin len) :
    src + j.val ∉ copyWrites dst len := by
  have hi := b.srcHigh
  have sep : src+j.val ∉ rg dst len := fun h =>
    Finset.disjoint_left.mp b.separated h (mem_rg.mpr ⟨by omega, by omega⟩)
  rw [mem_copy]
  rw [mem_rg] at sep
  omega

theorem Copying.back (h : Copying src dst y left m) (b : Region W src dst len) :
    Copying src dst y left (m.update ctl 1) := by
  have f := SameOutside.update_singleton m ctl 1
  have high := b.dstHigh
  have sub : {ctl} ⊆ copyWrites dst len := Finset.singleton_subset_iff.mpr (mem_copy.mpr (.inl rfl))
  refine ⟨(f 20 (by decide)).trans h.count, (f 21 (by decide)).trans h.fromPtr,
    (f 22 (by decide)).trans h.toPtr, (f 23 (by decide)).trans h.one,
    fun j => ((f.mono sub) _ (b.readOnly j)).trans (h.data j), fun j hj => ?_⟩
  exact (f _ (by rw [Finset.mem_singleton]; change dst+j.val ≠ 256; omega)).trans (h.done j hj)

def cellWrites (addr : ℕ) : Finset ℕ := {20,24,25,addr}

theorem cell_sub (j : Fin len) : cellWrites (dst+j.val) ⊆ copyWrites dst len := by
  intro l hl
  simp only [cellWrites, Finset.mem_insert, Finset.mem_singleton] at hl
  rw [mem_copy]
  omega

/-- No condition on the old destination word. The only indirect write in
this block is to column j, and the only indirect load is from column j. -/
theorem copy_cell (b : Region W src dst len) (j : Fin len)
    (h : Copying src dst y (j.val+1) m) (small : bits (y j) ≤ (W.env 0).width) :
    ∃ u, Ticket.Path W (cellWrites (dst+j.val)) (block copyOps) m u 5 [(src+j.val,y j)] ∧
      Copying src dst y j.val u := by
  have hs := b.srcHigh
  have hd := b.dstHigh
  have endS := b.srcEnd
  have endD := b.dstEnd
  have sep : ∀ {l : ℕ}, l ≤ 256 → src+j.val ≠ l := by intros; omega
  have cv : ((src : ℤ) + j.val).toNat = src+j.val := by omega
  have cv' : ((dst : ℤ) + j.val).toNat = dst+j.val := by omega
  have safe : safeBlock W copyOps m := by
    have one : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
    have fromPtr := address_word (w := W) (show src ≤ W.hi by omega)
    have toPtr := address_word (w := W) (show dst ≤ W.hi by omega)
    have cnt := address_word (w := W) (show j.val+1 ≤ W.hi by omega)
    have idx := address_word (w := W) (show j.val ≤ W.hi by omega)
    have fromWord := address_word (w := W) (show src+j.val ≤ W.hi by omega)
    have toWord := address_word (w := W) (show dst+j.val ≤ W.hi by omega)
    simp at fromPtr toPtr cnt idx fromWord toWord
    simp (disch := decide) [copyOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, h.count, h.one, h.fromPtr, h.toPtr,
      cv, cv', sep, h.data]
    omega
  have wr : writesIn (cellWrites (dst+j.val)) copyOps m := by
    simp [copyOps, writesIn, cellWrites, Named.Op.lower, writeAddress, eval, Finsupp.update_apply,
      h.count, h.one, h.toPtr, cv']
  have obs : Ticket.Path.observations copyOps m = [(src+j.val,y j)] := by
    simp (disch := decide) [copyOps, Ticket.Path.observations, Ticket.observe, Named.Op.lower,
      instruction, eval, Finsupp.update_apply, h.count, h.one, h.fromPtr, cv, sep, h.data]
  have f := Ticket.Path.block copyOps safe wr
  rw [obs] at f
  have fr := f.frame
  refine ⟨_, f, ?_, (fr 21 ?_).trans h.fromPtr, (fr 22 ?_).trans h.toPtr, (fr 23 ?_).trans h.one,
    fun i => ((fr.mono (cell_sub j)) _ (b.readOnly i)).trans (h.data i), ?_⟩
  · have ne : 20 ≠ dst+j.val := by omega
    simp [copyOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.count, h.one,
      h.toPtr, cv', ne]
  · simp [cellWrites]; omega
  · simp [cellWrites]; omega
  · simp [cellWrites]; omega
  · intro i hi
    rcases eq_or_lt_of_le hi with eq | lt
    · obtain rfl := Fin.ext eq
      simp (disch := decide) [copyOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
        h.count, h.one, h.fromPtr, h.toPtr, cv, cv', sep, h.data]
    · apply (fr _ _).trans (h.done i lt)
      simp only [cellWrites, Finset.mem_insert, Finset.mem_singleton]
      omega

end CVPRelease.PickRow
