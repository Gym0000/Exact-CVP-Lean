import ExactCVP.ReleaseRouteKey
import ExactCVP.ReleaseShear
import ExactCVP.ReleaseSetupCounters
import ExactCVP.Base
import RSA.RAM.Lib.Loop.Access

/-!
# Storage and arithmetic of the physical circular key

The data in a request specify the contents of the input registers and arrays.
The program itself is independent of the request. No initial contents are
specified for the destination, the temporary registers or the control word.
-/

namespace CVPRelease.KeyRow

open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.CircleKeys
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- A single signed row and an integral lift of a binary matrix. -/
structure Request where
  d : ℕ
  m : ℕ
  j : ℕ
  x : Vec (15*d + m)
  M : Maps (15*d) m
  src : ℕ
  mat : ℕ
  dst : ℕ

namespace Request

variable (a : Request)

abbrev rows := 15 * a.d
abbrev n := a.rows + a.m

/-- Maximum magnitude width, zero for the empty vector. -/
def wordBits := (List.ofFn a.x).foldr (fun x b => max (bits x) b) 0

theorem input_bits (i : Fin a.n) : bits (a.x i) ≤ a.wordBits :=
  by
    have h : a.x i ∈ List.ofFn a.x := List.mem_ofFn.mpr ⟨i, rfl⟩
    unfold wordBits
    generalize List.ofFn a.x = xs at *
    induction xs with
    | nil => simp at h
    | cons y ys ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp h with e | h
      · exact e.symm ▸ le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)

/-- The address contribution is added separately by `Window.env`. -/
def width := a.wordBits + a.n + a.j + 16

noncomputable abbrev key := RouteKey.vectorKey a.M (Shear.order a.d a.m) a.j a.x

def exponent := blocks a.j / 15 + 1
def cut := blocks a.j % 15 * a.d
def base : ℤ := ((2 ^ a.exponent : ℕ) : ℤ)

theorem exponent_le : a.exponent ≤ a.j + 1 := by
  unfold exponent
  cases a.j <;> simp only [blocks] <;> omega

theorem cut_le : a.cut ≤ a.rows :=
  Nat.mul_le_mul_right _ (Nat.mod_lt _ (by decide : 0 < 15)).le

theorem base_bits : bits a.base ≤ a.j + 2 := by
  rw [base, Setup.bits_nat, Nat.size_pow]
  exact Nat.succ_le_succ a.exponent_le

/-- The accumulator contains this prefix of the row product. -/
noncomputable def acc (i : Fin a.rows) (k : ℕ) : ℤ :=
  ((RouteKey.terms a.M (Shear.order a.d a.m) a.x i).take k).foldl (· + ·) 0

theorem acc_zero (i : Fin a.rows) : a.acc i 0 = 0 := by simp [acc]

theorem acc_succ (i : Fin a.rows) (k : Fin a.m) :
    a.acc i (k.val+1) = a.acc i k.val + (a.M i k).val * a.x (k.natAdd a.rows) := by
  have h : k.val < (RouteKey.terms a.M (Shear.order a.d a.m) a.x i).length := by
    simp [RouteKey.terms]
  rw [acc, List.take_succ_eq_append_getElem h, List.foldl_append, acc]
  simp only [RouteKey.terms, List.getElem_ofFn, List.foldl_cons, List.foldl_nil]
  rfl

theorem acc_bits (i : Fin a.rows) (k : ℕ) : bits (a.acc i k) ≤ a.wordBits + a.m :=
  (RouteKey.partial_width a.M (Shear.order a.d a.m) a.input_bits i k).trans
    (Nat.add_le_add_left (RouteKey.addressBits_le _) _)

theorem bit_bits (i : Fin a.rows) (k : Fin a.m) : bits ((a.M i k).val : ℤ) ≤ 1 := by
  rcases RouteKey.binary_lift a.M i k with h | h <;> rw [h] <;> decide

theorem prod_bits (i : Fin a.rows) (k : Fin a.m) :
    bits ((a.M i k).val * a.x (k.natAdd a.rows)) ≤ a.wordBits :=
  RouteKey.term_width a.M (Shear.order a.d a.m) a.input_bits i k

theorem modulus_eq (i : Fin a.rows) :
    RouteKey.modulus a.d a.j (Sum.inl (β := Fin a.m) i) =
      if i.val < a.cut then a.base + a.base else a.base := by
  change 2 * (2 : ℤ) ^ visits a.d a.j i = _
  simp only [visits, count, cut, base, exponent, Nat.cast_pow, Nat.cast_ofNat]
  split <;> simp only [pow_succ, Nat.add_zero] <;> ring

theorem upper_eq (hj : 0 < a.j) (i : Fin a.rows) :
    a.key (i.castAdd a.m) = (a.x (i.castAdd a.m) - a.acc i a.m) %
      RouteKey.modulus a.d a.j (Sum.inl (β := Fin a.m) i) := by
  rw [key, RouteKey.vectorKey, ite_eq_right hj.ne']
  simp only [Shear.order, Equiv.toFun_as_coe, finSumFinEquiv_symm_apply_castAdd,
    RouteKey.sheared, acc, RouteKey.terms]
  rw [List.take_of_length_le (by simp)]
  rfl

theorem parity_eq (i : Fin a.n) (h : a.j = 0 ∨ a.rows ≤ i.val) :
    a.key i = a.x i % 2 := by
  rw [key, RouteKey.vectorKey]
  split
  · rfl
  · cases i using Fin.addCases with
    | left i => simp only [Fin.val_castAdd] at h; have := i.isLt; omega
    | right k =>
      simp only [Shear.order, Equiv.toFun_as_coe, finSumFinEquiv_symm_apply_natAdd]
      rfl

end Request

/-- Physical ABI and row-major storage. -/
structure Stored (a : Request) (s : Memory) : Prop where
  dim : s 210 = a.d
  cols : s 211 = a.m
  level : s 212 = a.j
  src : s 213 = a.src
  mat : s 214 = a.mat
  dst : s 215 = a.dst
  coeff : ∀ i : Fin a.n, s (a.src + i.val) = a.x i
  entry : ∀ (i : Fin a.rows) (k : Fin a.m),
    s (a.mat + i.val * a.m + k.val) = (a.M i k).val

/-- The two read-only arrays may alias if their contents agree. -/
structure Layout (a : Request) (w : Window) : Prop where
  srcLow : 256 < a.src
  matLow : 256 < a.mat
  dstLow : 256 < a.dst
  srcEnd : a.src + a.n ≤ w.hi
  matEnd : a.mat + a.rows * a.m ≤ w.hi
  dstEnd : a.dst + a.n ≤ w.hi
  srcSep : Disjoint (rg a.dst a.n) (rg a.src a.n)
  matSep : Disjoint (rg a.dst a.n) (rg a.mat (a.rows * a.m))
  width : a.width ≤ w.width

def scratch := rg 20 40 ∪ ({256} : Finset ℕ)
def work := rg 40 20 ∪ ({256} : Finset ℕ)
def writes (a : Request) := scratch ∪ rg a.dst a.n

variable {a : Request} {w : Window} {s u : Memory}

theorem work_sub : work ⊆ scratch := by
  intro p
  simp only [work, scratch, Finset.mem_union, mem_rg, Finset.mem_singleton]
  omega

theorem scratch_sub : scratch ⊆ writes a := Finset.subset_union_left

theorem work_sub_writes : work ⊆ writes a := work_sub.trans scratch_sub

theorem flat_bound (i : Fin a.rows) (k : Fin a.m) :
    i.val * a.m + k.val < a.rows * a.m := by
  have h := Nat.mul_le_mul_right a.m i.isLt
  rw [Nat.succ_mul] at h
  omega

namespace Layout

theorem room (l : Layout a w) : 256 < w.hi := by
  have := l.srcLow
  have := l.srcEnd
  omega

theorem n_le (l : Layout a w) : a.n ≤ w.hi :=
  (Nat.le_add_left ..).trans l.srcEnd

theorem wide (l : Layout a w) : a.wordBits + a.n + a.j + 16 ≤ (w.env 0).width :=
  l.width.trans (by simp [Window.env]; omega)

theorem key_bits (l : Layout a w) (i : Fin a.n) : bits (a.key i) ≤ (w.env 0).width := by
  apply (RouteKey.vectorKey_width a.M (Shear.order a.d a.m) le_rfl a.x i).trans
  have := l.wide
  unfold RouteKey.residueBits
  omega

theorem reg (l : Layout a w) (p : ℕ) (hp : 210 ≤ p) (hq : p ≤ 255) : p ∉ writes a := by
  have := l.dstLow
  simp only [writes, scratch, Finset.mem_union, mem_rg, Finset.mem_singleton]
  omega

theorem src (l : Layout a w) (i : Fin a.n) : a.src + i.val ∉ writes a := by
  have h := l.srcLow
  have hs := Finset.disjoint_right.mp l.srcSep
    (show a.src + i.val ∈ rg a.src a.n by rw [mem_rg]; omega)
  simp only [writes, scratch, Finset.mem_union, Finset.mem_singleton, hs, or_false, mem_rg]
  omega

theorem mat (l : Layout a w) (i : Fin a.rows) (k : Fin a.m) :
    a.mat + i.val * a.m + k.val ∉ writes a := by
  have := l.matLow
  have hf := flat_bound i k
  have hs := Finset.disjoint_right.mp l.matSep
    (show a.mat + i.val * a.m + k.val ∈ rg a.mat (a.rows*a.m) by rw [mem_rg]; omega)
  simp only [writes, scratch, Finset.mem_union, Finset.mem_singleton, hs, or_false, mem_rg]
  omega

end Layout

theorem Stored.frame (h : Stored a s) (l : Layout a w) (f : SameOutside (writes a) s u) :
    Stored a u :=
  ⟨(f _ (l.reg _ (by decide) (by decide))).trans h.dim,
   (f _ (l.reg _ (by decide) (by decide))).trans h.cols,
   (f _ (l.reg _ (by decide) (by decide))).trans h.level,
   (f _ (l.reg _ (by decide) (by decide))).trans h.src,
   (f _ (l.reg _ (by decide) (by decide))).trans h.mat,
   (f _ (l.reg _ (by decide) (by decide))).trans h.dst,
   fun i => (f _ (l.src i)).trans (h.coeff i),
   fun i k => (f _ (l.mat i k)).trans (h.entry i k)⟩

end CVPRelease.KeyRow
