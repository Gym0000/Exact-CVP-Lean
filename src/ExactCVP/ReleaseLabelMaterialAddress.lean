import ExactCVP.ReleaseLabelMaterialScan

namespace CVPRelease.LabelMaterial

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {W : Window} {s : Memory} {r u n p : ℕ}

/-- The two consecutive ID words of every occurrence. -/
def IdsAt (s : Memory) (p : ℕ) (ids : Pairs r u) : Prop :=
  ∀ i : Fin r, s (p+i.val*2) = ((ids i).1.val : ℤ) ∧
    s (p+i.val*2+1) = ((ids i).2.val : ℤ)

theorem IdsAt.keep {ids : Pairs r u} {F : Finset ℕ} {z : Memory}
    (h : IdsAt s p ids) (free : Disjoint (rg p (r*2)) F) (fr : SameOutside F s z) :
    IdsAt z p ids := by
  intro i
  have eq := on_frame free fr
  have := Edge.row_end i 2
  exact ⟨(eq _ (mem_rg.mpr (by omega))).trans (h i).1,
    (eq _ (mem_rg.mpr (by omega))).trans (h i).2⟩

def idOps : Ops :=
  [.add ⟨234, by decide⟩ ⟨233, by decide⟩ ⟨233, by decide⟩,
   .add ⟨234, by decide⟩ ⟨224, by decide⟩ ⟨234, by decide⟩,
   .add ⟨235, by decide⟩ ⟨234, by decide⟩ ⟨231, by decide⟩,
   .load ⟨234, by decide⟩ ⟨234, by decide⟩,
   .load ⟨235, by decide⟩ ⟨235, by decide⟩]

theorem ids_exact {ids : Pairs r u} (i : Fin r)
    (buf : Buffer W p (r*2)) (hu : u.size ≤ (W.env 0).width)
    (one : s 231 = 1) (index : s 233 = (i.val : ℤ)) (base : s 224 = (p : ℤ))
    (data : IdsAt s p ids) :
    ∃ z, ExactRun W (block idOps) s z 5 {234,235} ∧ z 234 = ((ids i).1.val : ℤ) ∧
      z 235 = ((ids i).2.val : ℤ) := by
  have hb := buf.bound
  have hp := buf.high
  have hi := Edge.row_end i 2
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (i := i.val) (by omega)
  have wp : addressBits p ≤ (W.env 0).width := address_word buf.base
  have w1 : bits 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have ww : bits ((i.val : ℤ)+i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word (by omega)
  have wa : bits ((p : ℤ)+(i.val+i.val : ℤ)) ≤ (W.env 0).width := by
    rw [← Nat.cast_add, ← Nat.cast_add]
    exact address_word (by omega)
  have wb : bits ((p : ℤ)+(i.val+i.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Nat.cast_add, ← Nat.cast_add, ← Int.natCast_succ]
    exact address_word (by omega)
  have a : ((p : ℤ)+(i.val+i.val : ℤ)).toNat = p+i.val*2 := by omega
  have b : ((p : ℤ)+(i.val+i.val : ℤ)+1).toNat = p+i.val*2+1 := by omega
  have na : p+i.val*2 ≠ 234 := by omega
  have nb : p+i.val*2 ≠ 235 := by omega
  have nc : p+i.val*2+1 ≠ 234 := by omega
  have nd : p+i.val*2+1 ≠ 235 := by omega
  have widths (j : Fin u) : addressBits j.val ≤ (W.env 0).width :=
    (Nat.size_le_size j.isLt.le).trans hu
  have safe : safeBlock W idOps s := by
    simp [idOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, one, index, base, wi, wp, w1, ww, wa, wb, a, b,
      na, nb, nc, nd, (data i).1, (data i).2, widths]
    omega
  have wr : writesIn {234,235} idOps s := by
    simp [idOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_, ?_⟩ <;>
    simp [idOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, one, index, base,
      a, b, na, nb, nc, nd, (data i).1, (data i).2]

/-- Convert a row ID to an absolute address. The ID may be overwritten. -/
def locate (dst base idx dim : Fin 256) : Ops :=
  [.mul dst idx dim, .add dst base dst]

theorem locate_exact (dst base idx dim : Fin 256) (ne : base.val ≠ dst.val)
    (i : Fin r) (buf : Buffer W p (r*n)) (wn : n ≤ W.hi) (wr : r.size ≤ (W.env 0).width)
    (reg : s base.val = (p : ℤ)) (index : s idx.val = (i.val : ℤ))
    (stride : s dim.val = (n : ℤ)) :
    ∃ z, ExactRun W (block (locate dst base idx dim)) s z 2 {dst.val} ∧
      z dst.val = ((p+i.val*n : ℕ) : ℤ) := by
  have room := buf.room
  have wp : addressBits p ≤ (W.env 0).width := address_word buf.base
  have wi : addressBits i.val ≤ (W.env 0).width := (Nat.size_le_size i.isLt.le).trans wr
  have wd : addressBits n ≤ (W.env 0).width := address_word wn
  have wo : bits ((i.val : ℤ)*n) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    have := (buf.row i).base
    exact address_word (by omega)
  have safe : safeBlock W (locate dst base idx dim) s := by
    simp [locate, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, reg, index, stride, ne, wp, wi, wd, wo]
    omega
  have writes : writesIn {dst.val} (locate dst base idx dim) s := by
    simp [locate, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe writes, ?_⟩
  simp [locate, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, reg, index, stride, ne]

#print axioms idOps
#print axioms locate
#print axioms ids_exact
#print axioms locate_exact

end CVPRelease.LabelMaterial
