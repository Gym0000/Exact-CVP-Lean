module

public import RSA.RAM.Lib.Matrix.Cells
public import LinftySVP.Layered.Proofs.C5.Arithmetic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic

/-! The matrix encodings in the interface, with their exact offsets.
This also connects a logical schedule over declared blocks to `Local`. -/

@[expose] public section

namespace RSA.RAM.Lib.Matrix

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.C5
open RSA.Skeleton Compose

theorem flatten_ofFn {α : Type} {m n : ℕ} (f : Fin m → Fin n → α) :
    (List.ofFn (fun i => List.ofFn (f i))).flatten =
      List.ofFn (fun k : Fin (m*n) => f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := by
  let v : Vector (Vector α n) m := Vector.ofFn fun i => Vector.ofFn (f i)
  have hv : v.flatten.toList = (List.ofFn (fun i => List.ofFn (f i))).flatten := by
    have row (i : Fin m) : (Vector.ofFn (f i)).toArray.toList = List.ofFn (f i) :=
      Vector.toList_ofFn
    simp [v, Vector.flatten, Vector.toList, Array.toList_flatten, Function.comp_def]
  rw [← hv]
  apply List.ext_getElem
  · simp
  · intro k hk h'k
    simp [v, finProdFinEquiv, Fin.divNat, Fin.modNat]

def qwords (q : ℚ) : Fin 2 → ℤ := ![q.num, (q.den : ℤ)]

@[simp] theorem qwords_zero (q : ℚ) : qwords q 0 = q.num := rfl
@[simp] theorem qwords_one (q : ℚ) : qwords q 1 = (q.den : ℤ) := rfl

theorem qw_eq (q : ℚ) : qw q = List.ofFn (qwords q) := by
  simp [qw, List.ofFn_succ]

theorem zm_eq {m n : ℕ} (A : ZM m n) :
    zm A = List.ofFn (fun k : Fin (m*n) => A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) :=
  flatten_ofFn A

theorem qm_eq {m n : ℕ} (A : Mat m n) :
    qm A = List.ofFn (fun v : Fin ((m*n)*2) =>
      let (k, j) := finProdFinEquiv.symm v
      let (i, c) := finProdFinEquiv.symm k
      qwords (A i c) j) := by
  unfold qm
  simp only [qw_eq]
  let rows := List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin n => List.ofFn (qwords (A i j))))
  have hrows : rows.map List.flatten =
      List.ofFn (fun i : Fin m => (List.ofFn (fun j : Fin n => List.ofFn (qwords (A i j)))).flatten) := by
    simp only [rows, List.map_ofFn, Function.comp_def]
  rw [← hrows, ← List.flatten_flatten]
  unfold rows
  rw [
    flatten_ofFn (fun i : Fin m => fun j : Fin n => List.ofFn (qwords (A i j)))]
  exact flatten_ofFn _

@[simp] theorem zm_length {m n : ℕ} (A : ZM m n) : (zm A).length = m*n := by
  rw [zm_eq, List.length_ofFn]

@[simp] theorem qm_length {m n : ℕ} (A : Mat m n) : (qm A).length = (m*n)*2 := by
  rw [qm_eq, List.length_ofFn]

@[simp] theorem vw_length {n : ℕ} (z : Coeff n) : (vw z).length = n := List.length_ofFn

theorem pos_eq {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).val = i.val*n+j.val := by
  simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

/-- Executable indices carry only arithmetic and constructive bound proofs. -/
def denseIndex {m n : ℕ} (i : Fin m) (j : Fin n) : Fin (m*n) :=
  ⟨j.val+n*i.val, by
    apply Nat.lt_of_lt_of_le (Nat.add_lt_add_right j.isLt (n*i.val))
    rw [Nat.add_comm n, ← Nat.mul_succ, Nat.mul_comm m n]
    exact Nat.mul_le_mul_left n (Nat.succ_le_of_lt i.isLt)⟩

theorem denseIndex_eq {m n : ℕ} (i : Fin m) (j : Fin n) :
    denseIndex i j = finProdFinEquiv (i,j) := rfl

theorem rows_pos {m n k : ℕ} (h : k < m*n) : 0 < m := by
  cases m with
  | zero =>
    rw [Nat.zero_mul] at h
    exact (Nat.not_lt_zero _ h).elim
  | succ m => exact Nat.zero_lt_succ m

theorem cols_pos {m n k : ℕ} (h : k < m*n) : 0 < n := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n => exact Nat.zero_lt_succ n

def denseCoords {m n : ℕ} (i : Fin (m*n)) : Fin m × Fin n :=
  ((if h : i.val/n < m then ⟨i.val/n,h⟩ else ⟨0,rows_pos i.isLt⟩),
    ⟨i.val % n, Nat.mod_lt _ (cols_pos i.isLt)⟩)

@[simp] theorem denseCoords_eq {m n : ℕ} (i : Fin (m*n)) :
    denseCoords i = finProdFinEquiv.symm i := by
  unfold denseCoords
  rw [dite_eq_left ((Nat.div_lt_iff_lt_mul (cols_pos i.isLt)).mpr i.isLt)]
  rfl

def matCell (a : Slot s) (stride : ℕ) {m n : ℕ} (i : Fin m) (j : Fin n) : Slot s :=
  cell a stride (denseIndex i j).val

theorem zm_get {m n : ℕ} (A : ZM m n) (i : Fin m) (j : Fin n) :
    (zm A)[(finProdFinEquiv (i,j)).val]'(by rw [zm_length]; exact (finProdFinEquiv (i,j)).isLt) =
      A i j := by
  simp only [zm_eq, List.getElem_ofFn]
  change A (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = _
  rw [Equiv.symm_apply_apply]

theorem qm_get {m n : ℕ} (A : Mat m n) (i : Fin m) (j : Fin n) (b : Fin 2) :
    (qm A)[(finProdFinEquiv ((finProdFinEquiv (i,j)), b)).val]'(by
      rw [qm_length]; exact (finProdFinEquiv ((finProdFinEquiv (i,j)), b)).isLt) =
      qwords (A i j) b := by
  simp only [qm_eq, List.getElem_ofFn]
  let p := finProdFinEquiv (i,j)
  let k := finProdFinEquiv (p,b)
  change qwords (A (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).2) (finProdFinEquiv.symm k).2 = _
  dsimp only [k,p]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem word_size {xs : List ℤ} {z : ℤ} (hz : z ∈ xs) : bits z ≤ polySize xs :=
  (natAbs_size_le_zsize z).trans (zsize_le_polySize hz)

theorem zm_bits {m n : ℕ} (A : ZM m n) (i : Fin m) (j : Fin n) : bits (A i j) ≤ im A := by
  have h := List.getElem_mem (l := zm A) (n := (finProdFinEquiv (i,j)).val)
    (by rw [zm_length]; exact (finProdFinEquiv (i,j)).isLt)
  exact word_size ((zm_get A i j) ▸ h)

theorem vw_bits {n : ℕ} (z : Coeff n) (i : Fin n) : bits (z i) ≤ vecSize z :=
  word_size (by simp)

theorem qm_bits {m n : ℕ} (A : Mat m n) (i : Fin m) (j : Fin n) (b : Fin 2) :
    bits (qwords (A i j) b) ≤ width A := by
  have term : (FasterSVP.GDD26.encRat (A i j)).length ≤ FasterSVP.GDD26.size A := by
    rw [LinftySVP.Preprocessing.Encoding.size_eq_sum]
    have col := Finset.single_le_sum (f := fun c : Fin n => (FasterSVP.GDD26.encRat (A i c)).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have row := Finset.single_le_sum (f := fun r : Fin m =>
      ∑ c : Fin n, (FasterSVP.GDD26.encRat (A r c)).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact (col.trans row).trans (Nat.le_add_left ..)
  have bound := LinftySVP.Preprocessing.Encoding.encRat_length (A i j)
  unfold C5.width
  fin_cases b
  · change (A i j).num.natAbs.size ≤ _
    omega
  · change (((A i j).den : ℤ)).natAbs.size ≤ _
    rw [Int.natAbs_natCast]
    omega

/-- Prepare the section of the store described by the source encodings. -/
def Inputs {s : ℕ} (l : Layout s) (xs : Fin s → List ℤ) (σ : Store s) : Prop :=
  ∀ i, l.len (.input i) = (xs i).length ∧
    ∀ j : Fin (xs i).length, σ ((Slot.input i).shift j.val) = (xs i).get j

theorem Inputs.word {l : Layout s} {xs : Fin s → List ℤ} {σ : Store s}
    (h : Inputs l xs σ) (i : Fin s) (j : ℕ) (hj : j < (xs i).length) :
    l.valid ((Slot.input i).shift j) ∧ σ ((Slot.input i).shift j) = (xs i)[j] := by
  refine ⟨?_, (h i).2 ⟨j, hj⟩⟩
  change 0+j < l.len (.input i)
  simpa only [Nat.zero_add, (h i).1] using hj

theorem qm_inputWord {m n s : ℕ} {l : Layout s} {xs : Fin s → List ℤ} {σ : Store s}
    {p : Fin s} {A : Mat m n} (entry : Inputs l xs σ) (data : xs p = qm A)
    (i : Fin m) (j : Fin n) (b : Fin 2) :
    let a := (matCell (.input p) 2 i j).shift b.val
    l.valid a ∧ σ a = qwords (A i j) b := by
  let k := finProdFinEquiv (finProdFinEquiv (i,j),b)
  have hk : k.val < (xs p).length := by rw [data, qm_length]; exact k.isLt
  have h := entry.word p k.val hk
  have left : ((Slot.input p).shift k.val) = (matCell (Slot.input p) 2 i j).shift b.val := by
    rw [matCell, denseIndex_eq, cell, Slot.shift_shift]
    change (Slot.input p).shift (finProdFinEquiv (finProdFinEquiv (i,j),b)).val = _
    rw [pos_eq, Nat.mul_comm (finProdFinEquiv (i,j)).val 2]
  rw [left] at h
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [data, k, qm_get]

theorem local_job {s cap ticks wide : ℕ} (t : Text) (xs : Fin s → List ℤ) (ys : List ℤ)
    (src : List Buf) (dst tmp : ℕ) (shape : src.map Buf.xs = List.ofFn xs)
    (proof : ∀ (l : Layout s) (w : Window) (σ : Store s),
      l.Fits w → wide ≤ w.width → l.len .output = ys.length → l.len .work = cap →
      Inputs l xs σ →
      Job l w t ticks Set.univ σ (fun τ => ∀ i : Fin ys.length, τ ((Slot.output s).shift i.val) = ys.get i)) :
    Local t src dst tmp cap ys ticks wide := by
  apply local_of_runs
  intro w p ww m ptr words
  have len : src.length = s := by simpa using congrArg List.length shape
  let l := Layout.ofBuffers src len dst ys.length tmp cap
  let σ : Store s := fun a => m (l.addr a)
  have entry : Inputs l xs σ := by
    intro i
    let b := src.get (i.cast len.symm)
    have hb : b.xs = xs i := by
      have h := congrArg (fun a : List (List ℤ) => a[i.val]?) shape
      simpa [b, List.get_eq_getElem, List.getElem?_eq_getElem,
        show i.val < src.length by omega, i.isLt] using h
    change b.xs.length = (xs i).length ∧
      ∀ j : Fin (xs i).length, m (b.p+(0+j.val)) = (xs i).get j
    refine ⟨congrArg List.length hb, ?_⟩
    have stored := words b (List.get_mem src (i.cast len.symm))
    rw [hb] at stored
    exact fun j => by simpa only [Nat.zero_add] using stored j
  have h := proof l w σ (Layout.ofBuffers_fits len p) ww rfl rfl entry m
    (Layout.ofBuffers_rep len p ptr)
  apply h.result
  intro u _ ⟨τ, rep, _, value⟩ i
  have slot : l.valid ((Slot.output s).shift i.val) := by
    change 0+i.val < ys.length
    simpa only [Nat.zero_add] using i.isLt
  have valueAt := (rep.word _ slot).trans (value i)
  change u (dst+(0+i.val)) = ys.get i at valueAt
  simpa only [Nat.zero_add] using valueAt

theorem wordBudget {w : Window} {K B X : ℕ} (h : K*(X+1)^2 ≤ w.width)
    (hx : B ≤ K*(X+1)) : B ≤ (w.env 0).width :=
  (hx.trans (Nat.mul_le_mul_left _ ((Nat.le_self_pow (by decide) (X+1)) :
    X+1 ≤ (X+1)^2))).trans (h.trans (by simp [Window.env]; omega))

end RSA.RAM.Lib.Matrix
