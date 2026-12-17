import ExactCVP.ReleaseRouteKeysRAMKey

/-!
# One level of resident coefficients, paths and matrix entries

The width parameters below are bounds for the proof of the run. They are
not arguments in RAM. In particular the code will measure the largest path
it encounters, including the empty maximum on a level with no records.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteKeysRAM

open CVP CVP.BinaryFiber CVP.IntegerAveraging

/-- The last three pointers are for the reusable residue vector, the key
column and the raw side column. All matrices and tables are row major. -/
structure Table where
  d : ℕ
  m : ℕ
  j : ℕ
  u : ℕ
  X : Fin u → Vec (15*d+m)
  M : Maps (15*d) m
  R : Fin u → ℕ
  src : ℕ
  mat : ℕ
  paths : ℕ
  tmp : ℕ
  keys : ℕ
  flags : ℕ

namespace Table

variable (a : Table)
abbrev n := 15*a.d+a.m
abbrev w := RouteKey.residueBits a.j
abbrev b := PackRows.keyBits a.w a.n
def row (i : Fin a.u) := a.src + i.val*a.n
def request (i : Fin a.u) : KeyRow.Request :=
  ⟨a.d,a.m,a.j,a.X i,a.M,a.row i,a.mat,a.tmp⟩

noncomputable def vector (i : Fin a.u) := RouteKey.vectorKey a.M (Shear.order a.d a.m) a.j (a.X i)
noncomputable def key (i : Fin a.u) := RouteWord.merge a.w (a.R i) (a.vector i)
def side (i : Fin a.u) := RouteWord.side (a.R i)

def maximum (xs : List ℕ) := xs.foldr (fun x y => max y x) 0

theorem maximum_le {xs : List ℕ} {v : ℕ} : maximum xs ≤ v ↔ ∀ x ∈ xs, x ≤ v := by
  induction xs with
  | nil => simp [maximum]
  | cons y ys ih =>
    change max (maximum ys) y ≤ v ↔ _
    simp [max_le_iff, ih, and_comm]

theorem le_maximum {xs : List ℕ} {v : ℕ} (h : v ∈ xs) : v ≤ maximum xs :=
  maximum_le.mp le_rfl v h

/-- A computational form of the bit length for the cost expressions. -/
def bitCount (x : ℕ) := if x = 0 then 0 else x.log2 + 1

theorem bitCount_eq (x : ℕ) : bitCount x = x.size := by
  by_cases h : x = 0
  · simp [bitCount,h]
  · rw [bitCount,ite_eq_right h]
    apply eq_of_forall_ge_iff
    intro y
    rw [Nat.size_le,← Nat.log2_lt h]
    rfl

def coeffBits := maximum (List.ofFn fun i =>
  (List.ofFn (a.X i)).foldr (fun z b => max (bitCount z.natAbs) b) 0)

theorem coeffBits_eq : a.coeffBits = maximum (List.ofFn fun i => (a.request i).wordBits) := by
  simp only [coeffBits,bitCount_eq,KeyRow.Request.wordBits,request]
  rfl

/-- Maximum of the suffix already visited by the descending scan. -/
def peak (r : ℕ) := maximum ((List.ofFn a.R).drop r)

def pathBits := bitCount (a.peak 0)
theorem pathBits_eq : a.pathBits = (a.peak 0).size := bitCount_eq _
def radixBits := a.b + a.pathBits

/-- The remaining address allowance is supplied by Window.env. -/
def width := a.coeffBits + a.n + a.j + a.radixBits + 16

theorem peak_empty : a.peak a.u = 0 := by
  rw [peak,List.drop_eq_nil_of_le (by simp : (List.ofFn a.R).length ≤ a.u)]
  rfl

theorem peak_le (r : ℕ) : a.peak r ≤ a.peak 0 := by
  rw [peak,peak,List.drop_zero,maximum_le]
  exact fun _ h => le_maximum (List.mem_of_mem_drop h)

theorem le_peak (i : Fin a.u) {r : ℕ} (h : r ≤ i.val) : a.R i ≤ a.peak r := by
  apply le_maximum
  rw [List.mem_iff_getElem]
  refine ⟨i.val-r,by simp; omega,?_⟩
  rw [List.getElem_drop,List.getElem_ofFn]
  exact congrArg a.R (Fin.ext (Nat.add_sub_of_le h))

theorem peak_step (i : Fin a.u) :
    a.peak i.val = max (a.peak (i.val+1)) (a.R i) := by
  unfold peak
  rw [List.drop_eq_getElem_cons (by simp : i.val < (List.ofFn a.R).length),
    List.getElem_ofFn]
  rfl

theorem pathBits_le {l : ℕ} (hr : ∀ i, (a.R i).size ≤ l) : a.pathBits ≤ l := by
  have h : a.peak 0 ≤ 2^l-1 := by
    rw [peak,List.drop_zero,maximum_le]
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    have := Nat.size_le.mp (hr i)
    omega
  rw [pathBits_eq]
  exact Nat.size_le.mpr (by have := Nat.two_pow_pos l; omega)

theorem path_bound (i : Fin a.u) : (a.R i).size ≤ a.pathBits :=
  (Nat.size_le_size (a.le_peak i (Nat.zero_le _))).trans a.pathBits_eq.ge

theorem fits (i : Fin a.u) : Edge.Fits a.w (a.vector i) :=
  RouteKey.vectorKey_width a.M (Shear.order a.d a.m) le_rfl (a.X i)

theorem key_width (i : Fin a.u) : (a.key i).size ≤ a.radixBits :=
  RouteWord.merge_bits (a.fits i) (a.path_bound i)

theorem key_lt (i : Fin a.u) : a.key i < 2^a.radixBits := Nat.size_le.mp (a.key_width i)

theorem collision (i k : Fin a.u) : a.key i = a.key k ↔
    RouteWord.label (a.R i) = RouteWord.label (a.R k) ∧ a.vector i = a.vector k :=
  RouteWord.collision (a.fits i) (a.fits k)

theorem root (hj : a.j = 0) (i : Fin a.u) :
    a.key i = RouteWord.merge 1 (a.R i) (fun t => a.X i t % 2) := by
  unfold key vector w
  rw [hj]
  rfl

theorem side_nat (i : Fin a.u) : (a.side i).toNat = a.R i % 2 := by
  unfold side RouteWord.side
  by_cases h : a.R i % 2 = 1
  · simp [h]
  · simp [show a.R i % 2 = 0 by omega]

theorem word_le (i : Fin a.u) : (a.request i).wordBits ≤ a.coeffBits := by
  rw [a.coeffBits_eq]
  exact le_maximum (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem coeffBits_le {x : ℕ} (hx : Edge.FitsTable x a.X) : a.coeffBits ≤ x := by
  rw [a.coeffBits_eq]
  apply maximum_le.mpr
  intro y hy
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
  change (List.ofFn (a.X i)).foldr (fun z b => max (mag z) b) 0 ≤ x
  have bound : ∀ z ∈ List.ofFn (a.X i), mag z ≤ x := by
    intro z hz
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
    exact hx i k
  generalize List.ofFn (a.X i) = xs at *
  induction xs with
  | nil => exact Nat.zero_le _
  | cons z zs ih =>
    exact max_le (bound z (by simp)) (ih fun y hy => bound y (List.mem_cons_of_mem _ hy))

theorem fits_coeff : Edge.FitsTable a.coeffBits a.X :=
  fun i t => ((a.request i).input_bits t).trans (a.word_le i)

theorem width_le {x l : ℕ} (hx : Edge.FitsTable x a.X) (hr : ∀ i, (a.R i).size ≤ l) :
    a.width ≤ x + a.n + a.j + ((a.w+1)*a.n + l) + 16 := by
  have coeff := a.coeffBits_le hx
  have path := a.pathBits_le hr
  unfold width radixBits b PackRows.keyBits
  omega

#print axioms pathBits
#print axioms width

end Table

/-- Entry values in the protected caller bank. No preprocessing of
dimensions, powers, strides or path lengths is required. -/
structure Header (a : Table) (s : Mem) : Prop where
  dim : s 100 = a.d
  cols : s 101 = a.m
  level : s 102 = a.j
  rows : s 103 = a.u
  src : s 104 = a.src
  mat : s 105 = a.mat
  paths : s 106 = a.paths
  tmp : s 107 = a.tmp
  keys : s 108 = a.keys
  flags : s 109 = a.flags

structure Input (a : Table) (s : Mem) : Prop extends Header a s where
  coeff : Edge.TableAt s a.src a.X
  entry : ∀ (i : Fin (15*a.d)) (k : Fin a.m), s (a.mat+i.val*a.m+k.val) = (a.M i k).val
  pathsAt : Pilot.B.KeysAt s a.paths a.R

def sources (a : Table) :=
  rg a.src (a.u*a.n) ∪ rg a.mat (15*a.d*a.m) ∪ rg a.paths a.u

def targets (a : Table) := rg a.tmp a.n ∪ rg a.keys a.u ∪ rg a.flags a.u

/-- Separation is required only for writable regions. The three read-only
buffers can share cells when their specified values are compatible. -/
structure Layout (a : Table) (W : Window) : Prop where
  srcHigh : 256 < a.src
  matHigh : 256 < a.mat
  pathsHigh : 256 < a.paths
  tmpHigh : 256 < a.tmp
  keysHigh : 256 < a.keys
  flagsHigh : 256 < a.flags
  srcEnd : a.src+a.u*a.n ≤ W.hi
  matEnd : a.mat+15*a.d*a.m ≤ W.hi
  pathsEnd : a.paths+a.u ≤ W.hi
  tmpEnd : a.tmp+a.n ≤ W.hi
  keysEnd : a.keys+a.u ≤ W.hi
  flagsEnd : a.flags+a.u ≤ W.hi
  separate : Disjoint (targets a) (sources a)
  tmpKeys : Disjoint (rg a.tmp a.n) (rg a.keys a.u)
  tmpFlags : Disjoint (rg a.tmp a.n) (rg a.flags a.u)
  outputs : Disjoint (rg a.keys a.u) (rg a.flags a.u)
  wide : a.width ≤ W.width

end CVPRelease.RouteKeysRAM
