import ExactCVP.ReleaseLabelMaterialKey

namespace CVPRelease.LabelMaterial

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

/-- All payload regions use exclusive ends. Pointers need only fit the caller's window. -/
structure Buffer (W : Window) (p n : ℕ) : Prop where
  high : 256 < p
  bound : p+n ≤ W.hi

variable {W : Window} {p q r n i k : ℕ} {s z : Memory} {F : Finset ℕ}
namespace Buffer

theorem room (h : Buffer W p n) : 256 < W.hi :=
  h.high.trans_le ((Nat.le_add_right ..).trans h.bound)

theorem len (h : Buffer W p n) : n ≤ W.hi := (Nat.le_add_left ..).trans h.bound

theorem base (h : Buffer W p n) : p ≤ W.hi := (Nat.le_add_right ..).trans h.bound

theorem slot (h : Buffer W p n) (j : Fin n) : 256 < p+j.val ∧ p+j.val < W.hi :=
  ⟨h.high.trans_le (Nat.le_add_right ..), (Nat.add_lt_add_left j.isLt _).trans_le h.bound⟩

theorem row (h : Buffer W p (r*n)) (j : Fin r) : Buffer W (p+j.val*n) n :=
  ⟨h.high.trans_le (Nat.le_add_right ..), by
    rw [Nat.add_assoc]
    exact (Nat.add_le_add_left (Edge.row_end j n) _).trans h.bound⟩

theorem above (h : Buffer W p n) (hi : i ∈ rg p n) : 256 < i :=
  h.high.trans_le (mem_rg.mp hi).1

theorem below (h : Buffer W p n) (hi : i ≤ 256) : i ∉ rg p n :=
  fun e => Nat.not_lt_of_ge hi (h.above e)

end Buffer

theorem slot_mem (p : ℕ) (j : Fin n) : p+j.val ∈ rg p n :=
  mem_rg.mpr ⟨Nat.le_add_right .., by omega⟩

theorem row_sub (p n : ℕ) (j : Fin r) : rg (p+j.val*n) n ⊆ rg p (r*n) := by
  intro a ha
  rw [mem_rg] at ha ⊢
  have := Edge.row_end j n
  omega

theorem row_disj (p n : ℕ) {j l : Fin r} (ne : j ≠ l) :
    Disjoint (rg (p+j.val*n) n) (rg (p+l.val*n) n) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  rw [mem_rg] at ha hb
  rcases lt_or_gt_of_ne (show j.val ≠ l.val from fun e => ne (Fin.ext e)) with lt | lt
  · have := Nat.mul_le_mul_right n lt
    rw [Nat.succ_mul] at this
    omega
  · have := Nat.mul_le_mul_right n lt
    rw [Nat.succ_mul] at this
    omega

theorem keepRow {x : Fin n → ℤ} (data : RowAt s p x)
    (sep : Disjoint (rg p n) F) (fr : SameOutside F s z) : RowAt z p x :=
  fun j => (fr _ (Finset.disjoint_left.mp sep (slot_mem p j))).trans (data j)

theorem keepTable {X : IntTable r n} (data : TableAt s p X)
    (sep : Disjoint (rg p (r*n)) F) (fr : SameOutside F s z) : TableAt z p X :=
  fun j => keepRow (data j) (sep.mono_left (row_sub p n j)) fr

/-- Read a signed word at base plus index into a temporary register. -/
def fetch (dst base idx : Fin 256) : Ops :=
  [.add dst base idx, .load dst dst]

/-- The store address temporary is separate from the value register. -/
def put (val base idx : Fin 256) : Ops :=
  [.add ⟨246, by decide⟩ base idx, .store ⟨246, by decide⟩ val]

theorem fetch_exact (dst base idx : Fin 256) {x : ℤ}
    (reg : s base.val = (p : ℤ)) (off : s idx.val = (i : ℤ))
    (lo : 256 < p+i) (hi : p+i < W.hi) (data : s (p+i) = x)
    (wx : bits x ≤ (W.env 0).width) :
    ∃ z, ExactRun W (block (fetch dst base idx)) s z 2 {dst.val} ∧ z dst.val = x := by
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wi : addressBits i ≤ (W.env 0).width := address_word (i := i) (by omega)
  have wa : bits ((p : ℤ)+i) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hi.le
  have eff : ((p : ℤ)+i).toNat = p+i := by omega
  have ne : p+i ≠ dst.val := by omega
  have safe : safeBlock W (fetch dst base idx) s := by
    simp [fetch, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, reg, off, wp, wi, wa, eff, ne, data, wx]
    omega
  have wr : writesIn {dst.val} (fetch dst base idx) s := by
    simp [fetch, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [fetch, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, reg, off, eff, ne, data]

theorem put_exact (val base idx : Fin 256) (other : val.val ≠ 246) {x : ℤ}
    (reg : s base.val = (p : ℤ)) (off : s idx.val = (i : ℤ))
    (lo : 256 < p+i) (hi : p+i < W.hi) (data : s val.val = x)
    (wx : bits x ≤ (W.env 0).width) :
    ∃ z, ExactRun W (block (put val base idx)) s z 2 {246, p+i} ∧ z (p+i) = x := by
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wi : addressBits i ≤ (W.env 0).width := address_word (i := i) (by omega)
  have wa : bits ((p : ℤ)+i) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hi.le
  have eff : ((p : ℤ)+i).toNat = p+i := by omega
  have safe : safeBlock W (put val base idx) s := by
    simp [put, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, reg, off, wp, wi, wa, eff, other, data, wx]
    omega
  have wr : writesIn {246,p+i} (put val base idx) s := by
    simp [put, writesIn, Named.Op.lower, writeAddress, eval, Finsupp.update_apply,
      reg, off, eff]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [put, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, reg, off, eff, other, data]

#print axioms fetch
#print axioms put
#print axioms fetch_exact
#print axioms put_exact

end CVPRelease.LabelMaterial
