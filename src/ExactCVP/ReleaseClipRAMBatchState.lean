import ExactCVP.ReleaseClipRAMBatchCode

/-! # Resident table and loop invariant -/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

open Chunks (blockLog indirect)
open Edge (Observed Log loopLog)
open ScoreRAM (Traced)

variable {W : Window} {s y : Memory} {p q r m n u w : ℕ} {e : ℤ}
  {A : Spec.Basis m n} {X : IntTable m n} {z : Spec.Coeff n}
variable {l k : ℕ} {Z : IntTable l n}

structure BatchBase (p q r l u : ℕ) (e : ℤ) (X : IntTable m n) (s : Memory) : Prop where
  rows : s 210 = (m : ℤ)
  cols : s 211 = (n : ℤ)
  matrix : s 212 = (p : ℤ)
  target : s 213 = (q : ℤ)
  length : s 215 = (l : ℤ)
  table : s 216 = (r : ℤ)
  scale : s 217 = e
  exponent : s 218 = (u : ℤ)
  xs : TableAt s p X

structure BatchInput (p q r u : ℕ) (e : ℤ) (X : IntTable m n) (Z : IntTable l n)
    (s : Memory) : Prop where
  base : BatchBase p q r l u e X s
  data : TableAt s r Z

/-- The first k rows still hold the raw coefficients. -/
structure Progress (p q r u : ℕ) (e : ℤ) (A : Spec.Basis m n) (X : IntTable m n)
    (Z : IntTable l n) (k : ℕ) (s : Memory) : Prop where
  base : BatchBase p q r l u e X s
  init : Initialized q m u e s
  one : s 224 = 1
  count : s 223 = (k : ℤ)
  data : ∀ i : Fin l, RowAt s (r+i.val*n) (if i.val < k then Z i else Moves.clip A u (Z i))

theorem BatchBase.keep (h : BatchBase p q r l u e X s) (lay : BatchLayout W p q r m n l)
    (fr : SameOutside (batchWrites q r m n l) s y) : BatchBase p q r l u e X y := by
  have := lay.vHigh
  have := lay.zHigh
  have eq (a : ℕ) (lo : 210 ≤ a) (hi : a ≤ 218) (ne : a ≠ 214) : y a = s a :=
    fr _ (by rw [mem_batch]; omega)
  refine ⟨(eq 210 (by decide) (by decide) (by decide)).trans h.rows,
    (eq 211 (by decide) (by decide) (by decide)).trans h.cols,
    (eq 212 (by decide) (by decide) (by decide)).trans h.matrix,
    (eq 213 (by decide) (by decide) (by decide)).trans h.target,
    (eq 215 (by decide) (by decide) (by decide)).trans h.length,
    (eq 216 (by decide) (by decide) (by decide)).trans h.table,
    (eq 217 (by decide) (by decide) (by decide)).trans h.scale,
    (eq 218 (by decide) (by decide) (by decide)).trans h.exponent, ?_⟩
  intro i j
  have loc := Edge.row_mem p i j
  have no₁ := Finset.disjoint_left.mp lay.xq loc
  have no₂ := Finset.disjoint_left.mp lay.xr loc
  rw [mem_rg] at no₁ no₂
  have := lay.xHigh
  exact (fr _ (by rw [mem_batch]; omega)).trans (h.xs i j)

theorem BatchInput.setup (h : BatchInput p q r u e X Z s) (lay : BatchLayout W p q r m n l)
    (fr : SameOutside (setupWrites q m) s y) : BatchInput p q r u e X Z y := by
  have sub : setupWrites q m ⊆ batchWrites q r m n l :=
    Finset.subset_union_left.trans Finset.subset_union_right
  refine ⟨h.base.keep lay (fr.mono sub), fun i j => ?_⟩
  have := lay.zHigh
  have no := Finset.disjoint_right.mp lay.qr (Edge.row_mem r i j)
  rw [mem_rg] at no
  exact (fr _ (by rw [mem_setup]; omega)).trans (h.data i j)

theorem Progress.control (h : Progress p q r u e A X Z k s) (lay : BatchLayout W p q r m n l) :
    Progress p q r u e A X Z k (s.update ctl 1) := by
  have ctrl : ctl ∈ batchWrites q r m n l := by
    rw [mem_batch, show ctl = 256 from rfl]
    omega
  have base := h.base.keep lay ((SameOutside.refl _ _).update ctrl 1)
  have := lay.zHigh
  have := lay.vHigh
  refine ⟨base, ⟨fun i => ?_, ?_⟩, ?_, ?_, fun i j => ?_⟩
  · simp [show ctl = 256 from rfl, Finsupp.update_apply, show q+i.val ≠ 256 by omega,
      h.init.target i]
  · simp [show ctl = 256 from rfl, Finsupp.update_apply, h.init.limit]
  · simp [show ctl = 256 from rfl, Finsupp.update_apply, h.one]
  · simp [show ctl = 256 from rfl, Finsupp.update_apply, h.count]
  · simp [show ctl = 256 from rfl, Finsupp.update_apply, show r+i.val*n+j.val ≠ 256 by omega,
      h.data i j]

theorem batch_init (A : Spec.Basis m n) (lay : BatchLayout W p q r m n l)
    (h : BatchInput p q r u e X Z s) (init : Initialized q m u e s)
    (wl : l.size ≤ (W.env 0).width) :
    ∃ a, Traced W (block batchInit) s a 2 (batchWrites q r m n l) [none,none] ∧
      Progress p q r u e A X Z l a := by
  have room := lay.room
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have len : addressBits l ≤ (W.env 0).width := wl
  have safe : safeBlock W batchInit s := by
    simp [batchInit, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.base.length, len, one]
    omega
  have wr : writesIn {223,224} batchInit s := by
    simp [batchInit, writesIn, Named.Op.lower, writeAddress]
  have sub : ({223,224} : Finset ℕ) ⊆ batchWrites q r m n l := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_batch]
    omega
  have path := ExactRun.ofBlock _ safe wr
  have base := h.base.keep lay (path.frame.mono sub)
  have := lay.zHigh
  have := lay.vHigh
  refine ⟨_, ⟨path.enlarge sub, rfl, ?_⟩, base, ⟨fun i => ?_, ?_⟩, ?_, ?_, ?_⟩
  · apply Observed.ops _ (by simp [batchInit, Named.Op.lower])
    simp [batchInit, blockLog, Named.Op.lower, instruction, indirect]
  · exact (path.frame _ (by rw [Finset.mem_insert, Finset.mem_singleton]; omega)).trans
      (init.target i)
  · exact (path.frame _ (by decide)).trans init.limit
  · simp [batchInit, evalBlock, Named.Op.lower, eval, Finsupp.update_apply]
  · simp [batchInit, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.base.length]
  · intro i j
    rw [ite_eq_left i.isLt]
    exact (path.frame _ (by rw [Finset.mem_insert, Finset.mem_singleton]; omega)).trans (h.data i j)

#print axioms batch_init
#print axioms Progress.control
#print axioms BatchInput.setup
#print axioms BatchBase.keep

end CVPRelease.ClipRAM
