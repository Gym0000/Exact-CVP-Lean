import ExactCVP.ReleaseC5CompletionStep
import ExactCVP.ReleaseC5Identity

/-! Completion owns a vector of d read-only words followed (possibly after
a gap) by d² writable integers. The prefix here is the actual Mathlib list
fold in C5.completion; the machine index runs in precisely that order. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Completion
open Algorithm Structured Kit C5

structure Layout (w : Window) (d : ℕ) where
  vec : ℕ
  mat : ℕ
  above : 257 < vec
  separate : vec+d ≤ mat
  room : mat+d*d ≤ w.hi

theorem Layout.matrixAbove {w d} (l : Layout w d) : 257 < l.mat := by
  have := l.above; have := l.separate; omega

structure Ports {w d} (l : Layout w d) (z : Coeff d) (m : Memory) : Prop where
  rank : m 50=d
  vector : m 51=l.vec
  matrix : m 52=l.mat
  entry : ∀ j : Fin d, m (l.vec+j.val)=z j

def writes (p d : ℕ) : Finset ℕ :=
  {ctl,20,21} ∪ (Finset.Icc 30 44 ∪ Finset.Icc 54 75) ∪ Finset.Ico p (p+d*d)

theorem Ports.keep {w d l z m t} (h : @Ports w d l z m) (same : SameOutside (writes l.mat d) m t) :
    Ports l z t := by
  have large := l.matrixAbove
  have saved (i : ℕ) (hi : 50 ≤ i) (hj : i ≤ 52) := same i (by simp [writes,show ctl=256 from rfl]; omega)
  refine ⟨(saved 50 (by decide) (by decide)).trans h.rank,(saved 51 (by decide) (by decide)).trans h.vector,
    (saved 52 (by decide) (by decide)).trans h.matrix,?_⟩
  intro j
  have := l.separate; have := l.above
  exact (same _ (by simp [writes,show ctl=256 from rfl]; omega)).trans (h.entry j)

def initial {d} (z : Coeff d) (o : Fin d) : ℤ × Change d :=
  ((z o).natAbs,fun i j => if i=o ∧ j=o then (if z o<0 then -1 else 1) else if i=j then 1 else 0)

def next {d} (z : Coeff d) (o : Fin d) (s : ℤ × Change d) (j : Fin d) : ℤ × Change d :=
  if j=o ∨ z j=0 then s else
    let a := s.1
    let b := z j
    let g : ℤ := Int.gcd a b
    (g,Columns.mix s.2 o j (a/g) (b/g) (Int.gcdA a b) (Int.gcdB a b))

def stage {d} (z : Coeff d) (o : Fin d) (n : ℕ) :=
  ((List.finRange d).take n).foldl (next z o) (initial z o)

theorem stage_succ {d} (z : Coeff d) (o : Fin d) (j : Fin d) :
    stage z o (j.val+1) = next z o (stage z o j.val) j := by
  unfold stage
  rw [List.take_succ_eq_append_getElem (show j.val < (List.finRange d).length by simp)]
  simp

theorem stage_first {d} (z : Coeff d) (hd : 0 < d) :
    stage z ⟨0,hd⟩ 1 = initial z ⟨0,hd⟩ := by
  simpa [next,stage] using stage_succ z ⟨0,hd⟩ ⟨0,hd⟩

theorem stage_last {d} (z : Coeff d) (hd : 0<d) :
    (stage z ⟨0,hd⟩ d).2 = C5.completion z := by
  rw [stage,List.take_of_length_le (by simp)]
  unfold next initial Columns.mix C5.completion
  simp only [dite_eq_left hd,matrixView_read,neg_mul,sub_eq_add_neg,add_comm]

/-- Uniform operand width for the whole completion. Each successive column
increases the matrix bound by at most K.size+1. -/
def requiredWidth (d K : ℕ) := 2*K.size + (1+d*(K.size+1)) + 2
def rowWidth (j K : ℕ) := 1+j*(K.size+1)

theorem rowWidth_succ (j K : ℕ) : rowWidth j K + K.size+1 = rowWidth (j+1) K := by
  simp [rowWidth,Nat.add_mul,Nat.add_assoc]

theorem rowWidth_le {j d K} (h : j ≤ d) : rowWidth j K ≤ requiredWidth d K := by
  have mul := Nat.mul_le_mul_right (K.size+1) h
  unfold rowWidth requiredWidth; omega

structure Cursor {w d} (l : Layout w d) (z : Coeff d) (o : Fin d) (K j : ℕ) (m : Memory) : Prop where
  ports : Ports l z m
  index : m 54=j
  left : m 55=(d-j : ℕ)
  one : m 56=1
  gcd : m 20=(stage z o j).1
  bound : (m 20).natAbs ≤ K
  stored : Columns.Stored m l.mat (stage z o j).2
  size : ∀ i k, bits ((stage z o j).2 i k) ≤ rowWidth j K

end LinftySVP.Layered.Main.Impl.ReduceBasis.Completion
