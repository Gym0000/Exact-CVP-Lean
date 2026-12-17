import ExactCVP.ReleaseBackRAMCode

/-! # Calling convention, address bounds and the frame of each countdown -/

namespace CVPRelease.BackRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec)
open Edge (RowAt TableAt edgeWrites)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits

/-- Physical arguments other than the two counters. -/
structure Ports where
  matrix : ℕ
  target : ℕ
  out : ℕ
  stride : ℕ
  off : ℕ
  shifted : Bool

variable {W : Window} {s y : Mem} {p : Ports} {n k : ℕ}
  {A : Table n} {b o v : Vec n}

/-- Only the actual target addresses are reserved. Even gaps in a strided
target can be used for output when they are free of other input data. -/
structure Layout (W : Window) (p : Ports) (n : ℕ) : Prop where
  outHigh : 256 < p.out
  outEnd : p.out + n ≤ W.hi
  matrixHigh : 256 < p.matrix
  matrixEnd : p.matrix + n*n ≤ W.hi
  matrixFree : Disjoint (rg p.matrix (n*n)) (rg p.out n)
  positive : 0 < n → 0 < p.stride
  targetOK : ∀ i : Fin n, 256 < p.target + i.val*p.stride ∧
    p.target + i.val*p.stride < W.hi ∧ p.target + i.val*p.stride ∉ rg p.out n
  offsetOK : p.shifted = true → 256 < p.off ∧ p.off+n ≤ W.hi ∧
    Disjoint (rg p.off n) (rg p.out n)

theorem Layout.room (l : Layout W p n) : 256 < W.hi :=
  l.outHigh.trans_le ((Nat.le_add_right ..).trans l.outEnd)

theorem Layout.bound (l : Layout W p n) : n ≤ W.hi :=
  (Nat.le_add_left ..).trans l.outEnd

theorem Layout.row (l : Layout W p n) (i : Fin n) :
    Edge.RowLayout W (p.matrix+i.val*n) p.out n := by
  refine ⟨l.matrixHigh.trans_le (Nat.le_add_right ..), l.outHigh, ?_, l.outEnd⟩
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (Edge.row_end i n) _).trans l.matrixEnd

structure Args (p : Ports) (n k : ℕ) (s : Mem) : Prop where
  dim : s 210 = (n : ℤ)
  cut : s 211 = (k : ℤ)
  matrix : s 212 = (p.matrix : ℤ)
  target : s 213 = (p.target : ℤ)
  dest : s 214 = (p.out : ℤ)
  stride : s 215 = (p.stride : ℤ)
  off : p.shifted = true → s 216 = (p.off : ℤ)
  flag : s 217 = if p.shifted then 1 else 0

/-- No initialization or size constraint on the output, scratch or control. -/
structure Input (p : Ports) (k : ℕ) (A : Table n) (b o : Vec n) (s : Mem) : Prop where
  args : Args p n k s
  matrix : TableAt s p.matrix A
  target : ∀ i, s (p.target + i.val*p.stride) = b i
  shift : ∀ i, (if p.shifted then s (p.off + i.val) else 0) = o i

theorem Input.keep (h : Input p k A b o s) (l : Layout W p n)
    (fr : SameOutside (writes p.out n) s y) : Input p k A b o y := by
  have := l.outHigh
  have same (a : ℕ) (lo : 210 ≤ a) (hi : a ≤ 217) : y a = s a := by
    apply fr
    rw [mem_writes]
    omega
  have saved (a : ℕ) (high : 256 < a) (free : a ∉ rg p.out n) : y a = s a := by
    apply fr
    rw [mem_writes]
    rw [mem_rg] at free
    omega
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩, ?_, ?_, ?_⟩
  · exact (same _ (by decide) (by decide)).trans h.args.dim
  · exact (same _ (by decide) (by decide)).trans h.args.cut
  · exact (same _ (by decide) (by decide)).trans h.args.matrix
  · exact (same _ (by decide) (by decide)).trans h.args.target
  · exact (same _ (by decide) (by decide)).trans h.args.dest
  · exact (same _ (by decide) (by decide)).trans h.args.stride
  · exact fun on => (same _ (by decide) (by decide)).trans (h.args.off on)
  · exact (same _ (by decide) (by decide)).trans h.args.flag
  · intro i j
    have := Edge.flat_bound i j
    have := l.matrixHigh
    exact (saved _ (by omega)
      (Finset.disjoint_left.mp l.matrixFree (mem_rg.mpr (by omega)))).trans (h.matrix i j)
  · intro i
    exact (saved _ (l.targetOK i).1 (l.targetOK i).2.2).trans (h.target i)
  · intro i
    rw [← h.shift i]
    split
    · rename_i on
      obtain ⟨hi, _, sep⟩ := l.offsetOK on
      exact saved _ (by omega) (Finset.disjoint_left.mp sep (mem_rg.mpr (by omega)))
    · rfl

/-- Persistent working registers and the remaining count. -/
structure Live (p : Ports) (n j : ℕ) (s : Mem) : Prop where
  one : s 25 = 1
  count : s 26 = (j : ℤ)
  ptr : s 28 = (p.out : ℤ)
  dim : s 202 = (n : ℤ)

theorem Live.keep {j : ℕ} (h : Live p n j s) (fr : SameOutside edgeWrites s y) :
    Live p n j y :=
  ⟨(fr 25 (by decide)).trans h.one, (fr 26 (by decide)).trans h.count,
   (fr 28 (by decide)).trans h.ptr, (fr 202 (by decide)).trans h.dim⟩

theorem Live.control {j : ℕ} (h : Live p n j s) : Live p n j (s.update ctl 1) :=
  h.keep ((SameOutside.refl edgeWrites s).update (by decide : ctl ∈ edgeWrites) 1)

theorem edge_sub : edgeWrites ⊆ scratch := Edge.edge_subset.trans (Finset.subset_insert ..)

theorem scratch_sub : scratch ⊆ writes p.out n := Finset.subset_union_left

theorem ctrl_mem : ctl ∈ writes p.out n := scratch_sub (by decide)

theorem row_keep (h : RowAt s p.out v) (l : Layout W p n) (fr : SameOutside scratch s y) :
    RowAt y p.out v := by
  have := l.outHigh
  exact fun i => (fr _ (by rw [mem_scratch]; omega)).trans (h i)

/-- The stride itself can be large even for a one-word target. -/
def width (n w stride : ℕ) := 2 * Backsolve.limit n w + n + stride.size

theorem width_bounds (n w stride : ℕ) :
    w ≤ Backsolve.limit n w ∧ Backsolve.limit n w ≤ width n w stride ∧
    ScoreRAM.dotWidth (Backsolve.limit n w) n ≤ width n w stride ∧
    wordBits (stride : ℤ) ≤ width n w stride := by
  have h : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have e : wordBits (stride : ℤ) = stride.size := rfl
  unfold width ScoreRAM.dotWidth Backsolve.limit Backsolve.step
  rw [Nat.succ_mul]
  omega

#print axioms Input.keep
#print axioms width_bounds

end CVPRelease.BackRAM
