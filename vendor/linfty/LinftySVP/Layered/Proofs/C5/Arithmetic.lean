module

public import LinftySVP.Preprocessing.SizeReduction
public import Mathlib.Data.Int.GCD
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section


/-! Rational column arithmetic for ALNS20 §2.3 and MV13 §2. Indices in an
interval are zero based. All algorithmic declarations in this directory are
computable. Matrices passed across iterations are materialised. -/

namespace LinftySVP.Layered.Main.C5
open FasterSVP.GDD26 FasterSVP.GDD26.A4Math Preprocessing
open scoped BigOperators

abbrev Mat (m d : ℕ) := Matrix (Fin m) (Fin d) ℚ
abbrev Change (d : ℕ) := Matrix (Fin d) (Fin d) ℤ
abbrev Coeff (d : ℕ) := Fin d → ℤ
abbrev Point (m : ℕ) := Fin m → ℚ

/-- The wrapper stages array construction before the read closure is returned.
Without this boundary Lean can eta-expand tabulation and rebuild a whole
Gram table at each scalar lookup. -/
structure View (α : Type) where
  read : α

@[noinline] def matrixView {m d : ℕ} {α : Type} (A : Fin m → Fin d → α) :
    View (Fin m → Fin d → α) :=
  let rows := Vector.ofFn fun i => Vector.ofFn (A i)
  ⟨fun i j => rows[i][j]⟩

@[noinline] def vectorView {d : ℕ} {α : Type} (z : Fin d → α) : View (Fin d → α) :=
  let v := Vector.ofFn z
  ⟨fun i => v[i]⟩

@[inline] def tabulate {m d : ℕ} {α : Type} (A : Fin m → Fin d → α) : Fin m → Fin d → α :=
  (matrixView A).read

/-- Equation for finite tabulation (GDD26 App. A.4, coordinate convention). -/
@[simp] theorem tabulate_eq {m d : ℕ} {α : Type} (A : Fin m → Fin d → α) : tabulate A = A := by
  funext i j
  simp [tabulate,matrixView]

/-- GDD26 App. A.4, materialising an integer or rational table preserves every entry. -/
@[simp] theorem matrixView_read {m d : ℕ} {α : Type} (A : Fin m → Fin d → α) :
    (matrixView A).read = A := tabulate_eq _

def applyChange {m d} (A : Mat m d) (U : Change d) : Mat m d :=
  A * intMatrixRat U

/-- GDD26 App. A.4, tabulated change of column basis. -/
@[simp] theorem applyChange_eq {m d} (A : Mat m d) (U : Change d) :
    applyChange A U = A * intMatrixRat U := rfl

def combine {d} (U V : Change d) : Change d := U * V

def position {m d} (A : Mat m d) (z : Coeff d) : Point m :=
  A.mulVec fun i => (z i : ℚ)

def width {m d} (A : Mat m d) := m + d + size A + 1
def zwidth {d} (z : Coeff d) := 1 + ∑ i, ((z i).natAbs.size + 1)
/-- A charge in model units for a materialised, polynomial-size arithmetic
kernel. Indexed table loops charge this per probe, never per whole table. -/
def arithmeticFee (words : ℕ) := 64 * (words + 2)^8

/-- Each entry is an actual child invocation, with its rank, encoding size and
returned operation count. Nesting a child closes its local accounting. -/
structure Query where
  rows : ℕ
  rank : ℕ
  basis : Mat rows rank
  answer : Coeff rank
  ops : ℕ

structure Run (α : Type) where
  out : α
  localOps : ℕ
  calls : List Query
  peak : ℕ

def Run.work {α} (r : Run α) := r.localOps + (r.calls.map Query.ops).sum
def paid {α} (fee : ℕ) (v : α) : Run α := ⟨v, fee, [], 0⟩
def arithmetic {α} (w : ℕ) (v : α) : Run α := ⟨v, arithmeticFee w, [], w⟩

instance : Monad Run where
  pure v := paid 0 v
  bind x f := let y := f x.out
              ⟨y.out, x.localOps + y.localOps, x.calls ++ y.calls, max x.peak y.peak⟩

abbrev Oracle := {m d : ℕ} → Mat m d → Run (Coeff d)

def query (oracle : Oracle) {m d} (B : Mat m d) : Run (Coeff d) :=
  let r := oracle B
  ⟨r.out, arithmeticFee (width B + zwidth r.out), [⟨m,d,B,r.out,r.work⟩], max r.peak (width B + zwidth r.out)⟩

/-- Rectangular projected block. Out-of-range columns are zero only in the
total extension. Active calls always have start + len ≤ d. -/
def block {m d} (B : Mat m d) (start len : ℕ) : Mat m len :=
  let T := rationalGS B
  tabulate fun r j => if h : start + j.val < d then
    let c := col B ⟨_,h⟩
    c r - ∑ i : Fin d, if i.val < start then component (T i) c r else 0
  else 0

def embed {d len} (start : ℕ) (U : Change len) : Change d :=
  fun i j => if h : start ≤ i.val ∧ i.val - start < len ∧ start ≤ j.val ∧ j.val - start < len
    then U ⟨_,h.2.1⟩ ⟨_,h.2.2.2⟩ else if i = j then 1 else 0

/-- Intrinsic dual by triangular orthogonalisation. The j-th correction
enforces the j-th pairing while preserving all earlier pairings. -/
def dual {m d} (B : Mat m d) : Mat m d :=
  let T := rationalGS B
  let cols := Vector.ofFn fun (i : Fin d) =>
    (List.finRange d).foldl (fun (v : Point m) j =>
      let g := T j
      let c := ((if i = j then 1 else 0) - v ⬝ᵥ col B j) / (g ⬝ᵥ g)
      let a := Vector.ofFn fun s => v s + c * g s
      fun s => a[s]) 0
  tabulate fun r j => cols[j] r

def reverseDual {m d} (B : Mat m d) : Mat m d :=
  let D := dual B
  tabulate fun r j => D r j.rev

def returnDual {d} (U : Change d) : Change d :=
  let V := dual (intMatrixRat U)
  tabulate fun i j => (V i.rev j.rev).num

/-- Fold inverse Bézout row operations. After eliminating coordinate j the
first change column is the primitive part of the processed input prefix. -/
def completion {d} (z : Coeff d) : Change d :=
  if hd : 0 < d then
    let o : Fin d := ⟨0,hd⟩
    let init : Change d := fun i j => if i = o ∧ j = o then
      (if z o < 0 then -1 else 1) else if i = j then 1 else 0
    ((List.finRange d).foldl (fun (acc : ℤ × Change d) j =>
      if j = o ∨ z j = 0 then acc else
        let a := acc.1
        let b := z j
        let g : ℤ := Int.gcd a b
        let u := Int.gcdA a b
        let v := Int.gcdB a b
        let W := acc.2
        (g, (matrixView fun i l =>
          if l = o then W i o * (a/g) + W i j * (b/g)
          else if l = j then -W i o * v + W i j * u else W i l).read))
      ((z o).natAbs, init)).2
  else 1

def gsSq {m d} (A : Mat m d) (j : Fin d) := normSq (rationalGS A j)

def gsAt {m d} (A : Mat m d) (j : ℕ) : ℚ :=
  if h : j < d then gsSq A ⟨j,h⟩ else 0

def denominator {m d} (B : Mat m d) : ℕ := ∏ i, ∏ j, (B i j).den

/-- Squared covolume after clearing by a *fixed* positive multiplier. -/
def prefixVolume {m d} (D : ℕ) (B : Mat m d) (q : ℕ) : ℚ :=
  ∏ i : Fin d, if i.val < q then (D : ℚ)^2 * gsSq B i else 1

def lllPotential {m d} (D : ℕ) (B : Mat m d) : ℚ :=
  ∏ i : Fin d, prefixVolume D B (i.val + 1)

def swapCols {d} (a b : Fin d) : Change d :=
  fun i j => if i = Equiv.swap a b j then 1 else 0

/-- Classical δ = 3/4. A tie in Lovász's test keeps the columns in order.
The lowest failing pair is swapped after the entire size-reduction pass. -/
def badPair {m d} (B : Mat m d) : Option (Fin d × Fin d) := Id.run do
  for j in List.finRange d do
    if 0 < j.val then
      let i : Fin d := ⟨j.val-1, by omega⟩
      let g := rationalGS B i
      let t := col B j ⬝ᵥ g
      if (3/4 : ℚ) * gsSq B i > gsSq B j + t^2 / gsSq B i then return some (i,j)
  return none

def lllLoop {m d} (B : Mat m d) : ℕ → Change d → Run (Change d)
  | 0, U => paid 1 U
  | fuel+1, U => do
    let A := (matrixView (applyChange B U)).read
    let R := (matrixView (sizeReductionChange A 0)).read
    let V := (matrixView (combine U R)).read
    let C := (matrixView (applyChange B V)).read
    let _ ← arithmetic (width B + width A + width C + width (intMatrixRat V)) ()
    match badPair C with
    | none => pure V
    | some (i,j) => lllLoop B fuel (matrixView (combine V (swapCols i j))).read

def lll {m d} (B : Mat m d) : Run (Change d) := do
  let P := lllPotential (denominator B) B
  let _ ← arithmetic (width B + P.num.natAbs.size) ()
  lllLoop B (4 * (P.num.natAbs.size + 1)) 1

namespace ArithmeticProof

def intervalCols {m d} (B : Mat m d) (p r : ℕ) (bound : p+r ≤ d) : Mat m r :=
  fun i j => B i ⟨p+j.val, by have := j.isLt; omega⟩

def leading {m d} (B : Mat m d) (p : ℕ) (bound : p ≤ d) : Mat m p :=
  fun i j => B i (j.castLE bound)

theorem leading_rank {m d} (B : Mat m d) (h : FullColRank B) (p : ℕ) (bound : p ≤ d) :
    FullColRank (leading B p bound) :=
  h.comp (Fin.castLE bound) (by intro x y e; exact Fin.ext (congrArg (fun i : Fin d => i.val) e))

theorem block_projection {m d} (B : Mat m d) (h : FullColRank B)
    (p r : ℕ) (bound : p+r ≤ d) :
    block B p r = A4.orthogonalProjection (leading B p (by omega)) * intervalCols B p r bound := by
  ext i j
  have hj : p+j.val < d := by have := j.isLt; omega
  let a : Fin d := ⟨p,by omega⟩
  let b : Fin d := ⟨p+j.val,hj⟩
  change _ = (A4.orthogonalProjection (prefixMatrix B a)).mulVec (col B b) i
  rw [← (congrFun (residual_eq_projection B a (prefixMatrix_fullColRank B h a) (col B b)) i)]
  have cut : Finset.Iio a = Finset.univ.filter (fun t : Fin d => t.val < p) := by
    ext t
    simp [a,Fin.lt_def]
  simp only [block, tabulate_eq, dite_eq_left hj, Preprocessing.residual, Pi.sub_apply,
    Finset.sum_apply, cut, Finset.sum_filter, a, b, col, ite_apply, Pi.zero_apply]

theorem gs_residual {m d} (B : Mat m d) (j : Fin d) :
    rationalGS B j = Preprocessing.residual B j (col B j) := by
  apply toE_injective
  rw [rationalGS_spec,toE_residual,gs,InnerProductSpace.gramSchmidt_def]
  simp only [Submodule.starProjection_singleton]
  rfl

theorem first_block_col {m d p r} (B : Mat m d) (bound : p+r ≤ d) (hr : 0 < r) :
    col (block B p r) ⟨0,hr⟩ = rationalGS B ⟨p,by omega⟩ := by
  let j : Fin d := ⟨p,by omega⟩
  change _ = rationalGS B j
  rw [gs_residual]
  have cut : Finset.Iio j = Finset.univ.filter (fun a : Fin d => a.val < p) := by
    ext a
    simp [j,Fin.lt_def]
  funext i
  simp [block, col,Preprocessing.residual, j, show p < d by omega, cut, Finset.sum_filter, ite_apply]

open scoped MatrixOrder in
theorem gram_positive {m r} (B : Mat m r) (h : FullColRank B) :
    0 < (B.transpose * B).det := by
  have pos : (B.transpose * B).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self B
  exact (pos.posDef_iff_det_ne_zero.mpr (A4.gram_isUnit B h).ne_zero).det_pos

abbrev gramDet {m d} (B : Mat m d) : ℚ := (B.transpose * B).det

/-- The Schur complement of the leading Gram matrix is the Gram matrix of the projected block. -/
theorem gram_split {m d} (B : Mat m d) (h : FullColRank B) {p r}
    (bound : p+r ≤ d) :
    gramDet (leading B (p+r) bound) =
      gramDet (leading B p (by omega)) * gramDet (block B p r) := by
  let F := leading B p (by omega)
  let A := intervalCols B p r bound
  let H := leading B (p+r) bound
  let P := A4.orthogonalProjection F
  have hf := leading_rank B h p (by omega)
  have cols : H.submatrix id finSumFinEquiv = Matrix.fromCols F A := by
    ext i j
    cases j <;> rfl
  have g : gramDet H = ((Matrix.fromCols F A).transpose * Matrix.fromCols F A).det := by
    rw [gramDet,← cols, ← Matrix.det_submatrix_equiv_self finSumFinEquiv (H.transpose*H)]
    rfl
  have symm : P.transpose = P := by
    simp only [P,A4.orthogonalProjection,Matrix.transpose_sub,Matrix.transpose_one,
      Matrix.transpose_mul,Matrix.transpose_nonsing_inv,Matrix.transpose_transpose,Matrix.mul_assoc]
  have proj : (P*A).transpose*(P*A) = A.transpose*A -
      (A.transpose*F)*(F.transpose*F)⁻¹*(F.transpose*A) := by
    rw [Matrix.transpose_mul,symm,← Matrix.mul_assoc,Matrix.mul_assoc A.transpose P P,
      A4.orthogonalProjection_idempotent _ hf]
    simp only [A4.orthogonalProjection,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,
      Matrix.mul_assoc]
    rfl
  let := Matrix.invertibleOfIsUnitDet (F.transpose*F) (A4.gram_isUnit _ hf)
  change gramDet H = gramDet F * gramDet _
  rw [g,Matrix.transpose_fromCols,Matrix.fromRows_mul_fromCols,Matrix.det_fromBlocks₁₁,
    Matrix.invOf_eq_nonsing_inv,block_projection B h p r bound]
  exact congrArg (fun T : Mat r r => gramDet F * T.det) proj.symm

theorem gram_step {m d} (B : Mat m d) (h : FullColRank B) (p : ℕ) (bound : p < d) :
    gramDet (leading B (p+1) bound) =
      gramDet (leading B p bound.le) * gsSq B ⟨p,bound⟩ := by
  rw [gram_split B h bound]
  congr 1
  rw [gramDet,Matrix.det_fin_one]
  let C := block B p 1
  change (col C 0 ⬝ᵥ col C 0) = _
  have ec : col C 0 = rationalGS B ⟨p,bound⟩ := first_block_col B (p := p) (r := 1) (by omega) (by decide)
  rw [ec]
  simp [gsSq,normSq,dotProduct,pow_two]

theorem prefix_succ {m d} (B : Mat m d) (D : ℕ) (i : Fin d) :
    prefixVolume D B (i.val+1) = prefixVolume D B i.val * ((D : ℚ)^2 * gsSq B i) := by
  have cut : Finset.univ.filter (fun k : Fin d => k.val < i.val+1) =
      insert i (Finset.univ.filter (fun k : Fin d => k.val < i.val)) := by
    ext k
    simp only [Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff]
    omega
  unfold prefixVolume
  rw [← Finset.prod_filter,← Finset.prod_filter,cut,Finset.prod_insert (by simp)]
  exact mul_comm _ _

theorem prefix_gram {m d} (B : Mat m d) (h : FullColRank B)
    (D p : ℕ) (bound : p ≤ d) :
    prefixVolume D B p = (D : ℚ)^(2*p) * gramDet (leading B p bound) := by
  induction p with
  | zero => simp [prefixVolume,gramDet]
  | succ p ih =>
    have hp : p < d := by omega
    rw [prefix_succ B D ⟨p,hp⟩,ih hp.le,gram_step B h p hp,Nat.mul_add,pow_add]
    ring

theorem clear_integral {m d} (B : Mat m d) :
    ∃ Z : Matrix (Fin m) (Fin d) ℤ, (denominator B : ℚ) • B = intMatrixRat Z := by
  have dv (i : Fin m) (j : Fin d) : (B i j).den ∣ denominator B :=
    (Finset.dvd_prod_of_mem (fun t => (B i t).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun s => ∏ t, (B s t).den) (Finset.mem_univ i))
  choose u hu using dv
  refine ⟨fun i j => (u i j : ℤ) * (B i j).num, ?_⟩
  ext i j
  change (denominator B : ℚ) * B i j = ((↑(u i j) * (B i j).num : ℤ) : ℚ)
  rw [hu i j]
  push_cast
  have en := (div_eq_iff (by exact_mod_cast (B i j).den_ne_zero)).mp (Rat.num_div_den (B i j))
  linear_combination -(u i j : ℚ)*en

theorem prefix_cleared_integer {m d} (B : Mat m d) (h : FullColRank B)
    (D p : ℕ) (hp : p ≤ d) (hd : 0 < D)
    (integral : ∃ Z : Matrix (Fin m) (Fin d) ℤ, (D : ℚ) • B = intMatrixRat Z) :
    ∃ n : ℕ, 0 < n ∧ prefixVolume D B p = n := by
  obtain ⟨Z,hZ⟩ := integral
  let H := leading B p hp
  let T := Z.submatrix id (Fin.castLE hp)
  have eq : (D : ℚ) • H = intMatrixRat T := by
    ext i j
    exact congrFun (congrFun hZ i) (j.castLE hp)
  have detEq : prefixVolume D B p = ((T.transpose*T).det : ℤ) := by
    rw [prefix_gram B h D p hp]
    have e := congrArg (fun A : Mat m p => (A.transpose*A).det) eq
    change (((D : ℚ) • H).transpose * ((D : ℚ) • H)).det =
      ((intMatrixRat T).transpose * intMatrixRat T).det at e
    simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Matrix.det_smul,Fintype.card_fin,← sq] at e
    rw [pow_mul]
    refine e.trans ?_
    rw [Int.cast_det]
    congr 1
    ext i j
    simp [intMatrixRat,Matrix.mul_apply]
  have pos : 0 < prefixVolume D B p := by
    rw [prefix_gram B h D p hp]
    exact mul_pos (pow_pos (by exact_mod_cast hd) _) (gram_positive _ (leading_rank B h _ hp))
  have zi : 0 < (T.transpose*T).det := by exact_mod_cast detEq ▸ pos
  refine ⟨(T.transpose*T).det.toNat,by omega,?_⟩
  exact detEq.trans (by exact_mod_cast (Int.toNat_of_nonneg zi.le).symm)

theorem denominator_positive {m d} (B : Mat m d) : 0 < denominator B :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _

theorem volume_nonneg {m d} (B : Mat m d) (D q : ℕ) : 0 ≤ prefixVolume D B q := by
  apply Finset.prod_nonneg
  intro a _
  split
  · apply mul_nonneg (sq_nonneg _)
    unfold gsSq normSq
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact zero_le_one

theorem change_combine {m d} (B : Mat m d) (U V : Change d) :
    applyChange B (combine U V) = applyChange (applyChange B U) V := by
  simp only [applyChange,combine,intMatrixRat,Matrix.map_mul,Matrix.mul_assoc]

theorem clear_change {m d} (B : Mat m d) (U : Change d) :
    ∃ Z : Matrix (Fin m) (Fin d) ℤ, (denominator B : ℚ) • applyChange B U = intMatrixRat Z := by
  obtain ⟨A,hA⟩ := clear_integral B
  refine ⟨A*U,?_⟩
  rw [applyChange,← Matrix.smul_mul,hA]
  simp only [intMatrixRat,Matrix.map_mul]

theorem swap_unit {d} (i j : Fin d) : IsUnit (swapCols i j).det := by
  apply Matrix.isUnit_det_of_right_inverse (B := swapCols i j)
  ext a b
  simp [Matrix.mul_apply, swapCols, Matrix.one_apply, mul_ite]

theorem norm_dot {m} (v : Point m) : normSq v = v ⬝ᵥ v := by
  simp [normSq,dotProduct,pow_two]

theorem gs_pos {m d} (B : Mat m d) (h : FullColRank B) (j : Fin d) :
    0 < gsSq B j := by
  have e := gram_positive _ (leading_rank B h (j.val+1) j.isLt)
  change 0 < gramDet _ at e
  rw [gram_step B h j.val j.isLt] at e
  exact pos_of_mul_pos_right e (gram_positive _ (leading_rank B h j.val j.isLt.le)).le

theorem fold_indices {d} {α : Type} (f : α → Fin d → α) (a : α)
    (P : ℕ → α → Prop) (start : P 0 a)
    (step : ∀ (j : Fin d) v, P j.val v → P (j.val+1) (f v j)) :
    P d ((List.finRange d).foldl f a) := by
  have take (k : ℕ) (hk : k ≤ d) : P k (((List.finRange d).take k).foldl f a) := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      have bound : k < (List.finRange d).length := by simpa using hk
      rw [List.take_succ_eq_append_getElem bound,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [List.getElem_finRange]
      exact step ⟨k,hk⟩ _ (ih (by omega))
  simpa only [List.take_of_length_le (show (List.finRange d).length ≤ d by simp)] using take d le_rfl

theorem gs_in_range {m d} (B : Mat m d) (j : Fin d) :
    rationalGS B j ∈ LinearMap.range B.mulVecLin := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [gs_residual,Preprocessing.residual]
    apply Submodule.sub_mem
    · rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j,rfl⟩
    · apply Submodule.sum_mem
      intro i hi
      exact Submodule.smul_mem _ _ (ih i (Finset.mem_Iio.mp hi))

theorem gs_col_pair {m d} (B : Mat m d) (j : Fin d) :
    rationalGS B j ⬝ᵥ col B j = rationalGS B j ⬝ᵥ rationalGS B j := by
  apply Rat.cast_injective (α := ℝ)
  rw [← inner_toE,← inner_toE,rationalGS_spec,real_inner_comm,inner_col_gs_self,
    real_inner_self_eq_norm_sq]

theorem gs_prior_pair {m d} (B : Mat m d) {i j : Fin d} (hij : i < j) :
    rationalGS B j ⬝ᵥ col B i = 0 := by
  apply Rat.cast_injective (α := ℝ)
  rw [← inner_toE,rationalGS_spec,Rat.cast_zero]
  exact InnerProductSpace.gramSchmidt_inv_triangular ℝ _ hij

def dualStep {m d} (B : Mat m d) (i : Fin d) (v : Point m) (j : Fin d) : Point m :=
  let g := rationalGS B j
  v + (((if i = j then 1 else 0) - v ⬝ᵥ col B j) / (g ⬝ᵥ g)) • g

/-- Each correction stays in the column space and fixes one further pairing. -/
theorem dual_column {m d} (B : Mat m d) (h : FullColRank B) (i : Fin d) :
    col (dual B) i ∈ LinearMap.range B.mulVecLin ∧
      ∀ j, col (dual B) i ⬝ᵥ col B j = (if i = j then 1 else 0) := by
  have evalCol : col (dual B) i = (List.finRange d).foldl (dualStep B i) 0 := by
    funext r
    simp only [dual,tabulate_eq,col,Fin.getElem_fin,Vector.getElem_ofFn]
    rfl
  let P (k : ℕ) (v : Point m) := v ∈ LinearMap.range B.mulVecLin ∧
    ∀ j : Fin d, j.val < k → v ⬝ᵥ col B j = (if i = j then 1 else 0)
  have final := fold_indices (dualStep B i) 0 P
    ⟨Submodule.zero_mem _, fun _ hn => (Nat.not_lt_zero _ hn).elim⟩ (by
      intro j v hv
      refine ⟨Submodule.add_mem _ hv.1 (Submodule.smul_mem _ _ (gs_in_range B j)),?_⟩
      intro k hk
      simp only [dualStep,add_dotProduct,smul_dotProduct,smul_eq_mul]
      by_cases e : k = j
      · subst k
        have hn : rationalGS B j ⬝ᵥ rationalGS B j ≠ 0 := by
          simpa [gsSq,norm_dot] using (gs_pos B h j).ne'
        rw [gs_col_pair,div_mul_cancel₀ _ hn]
        ring
      · have ne : k.val ≠ j.val := fun q => e (Fin.ext q)
        have lt : k < j := by change k.val < j.val; omega
        rw [gs_prior_pair B lt,mul_zero,add_zero]
        exact hv.2 k lt)
  rw [evalCol]
  exact ⟨final.1,fun j => final.2 j j.isLt⟩

theorem bad_adjacent {m d} (B : Mat m d) (i j : Fin d) (hit : badPair B = some (i,j)) :
    i.val+1 = j.val ∧ gsSq B j + (col B j ⬝ᵥ rationalGS B i)^2 / gsSq B i < 3/4 * gsSq B i := by
  unfold badPair at hit
  generalize List.finRange d = xs at hit
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.forIn_cons] at hit
    by_cases ha : 0 < a.val
    · let b : Fin d := ⟨a.val-1,by omega⟩
      simp only [ite_eq_left ha,gt_iff_lt] at hit
      by_cases hb : gsSq B a + (col B a ⬝ᵥ rationalGS B b)^2 / gsSq B b < 3/4 * gsSq B b
      · rw [ite_eq_left hb] at hit
        change some (b,a) = some (i,j) at hit
        have same := Option.some.inj hit
        have ei : i = b := (congrArg Prod.fst same).symm
        have ej : j = a := (congrArg Prod.snd same).symm
        rw [ei,ej]
        exact ⟨by dsimp [b]; omega,hb⟩
      · rw [ite_eq_right hb] at hit
        exact ih hit
    · simp only [ite_eq_right ha] at hit
      exact ih hit

theorem swap_entry {m d} (B : Mat m d) (i j : Fin d) (r : Fin m) (k : Fin d) :
    applyChange B (swapCols i j) r k = B r (Equiv.swap i j k) := by
  simp [applyChange,Matrix.mul_apply,intMatrixRat,swapCols,apply_ite]

theorem swap_col {m d} (B : Mat m d) (i j k : Fin d) :
    col (applyChange B (swapCols i j)) k = col B (Equiv.swap i j k) := by
  funext r
  exact swap_entry B i j r k

theorem gram_perm {m q} (A : Mat m q) (e : Equiv.Perm (Fin q)) :
    gramDet (A.submatrix id e) = gramDet A := by
  have prod := Matrix.submatrix_mul_equiv A.transpose A e (Equiv.refl _) e
  exact (congrArg Matrix.det prod).trans (Matrix.det_submatrix_equiv_self e _)

/-- A prefix ending before both swapped columns or containing both has the same Gram determinant. -/
theorem swap_volume_eq {m d} (B : Mat m d) (h : FullColRank B) (D : ℕ)
    {i j : Fin d} (adj : i.val+1 = j.val) (q : ℕ) (bound : q ≤ d) (other : q ≠ j.val) :
    prefixVolume D (applyChange B (swapCols i j)) q = prefixVolume D B q := by
  rw [prefix_gram (applyChange B (swapCols i j)) (fullColRank_mul_intMatrix B h _ (swap_unit i j)) D q bound,
    prefix_gram B h D q bound]
  congr 1
  by_cases small : q ≤ i.val
  · congr 1
    ext r k
    change applyChange B _ r (k.castLE bound) = B r (k.castLE bound)
    rw [swap_entry,Equiv.swap_apply_of_ne_of_ne]
    · intro eq
      have := congrArg Fin.val eq
      have := k.isLt
      simp at *
      omega
    · intro eq
      have := congrArg Fin.val eq
      have := k.isLt
      simp at *
      omega
  · let x : Fin q := ⟨i.val,by omega⟩
    let y : Fin q := ⟨j.val,by omega⟩
    have cols : leading (applyChange B (swapCols i j)) q bound =
        (leading B q bound).submatrix id (Equiv.swap x y) := by
      ext r k
      change applyChange B _ r (k.castLE bound) = B r ((Equiv.swap x y k).castLE bound)
      rw [swap_entry]
      by_cases kx : k = x
      · subst k
        simp [x,y]
      by_cases ky : k = y
      · subst k
        simp [x,y]
      rw [Equiv.swap_apply_of_ne_of_ne kx ky,Equiv.swap_apply_of_ne_of_ne]
      · intro e
        exact kx (Fin.ext (congrArg (fun t : Fin d => t.val) e))
      · intro e
        exact ky (Fin.ext (congrArg (fun t : Fin d => t.val) e))
    rw [cols,gram_perm]

/-- At the earlier position, the swapped residual is the old later GS vector plus its component along the earlier GS vector. -/
theorem swap_height {m d} (B : Mat m d) (h : FullColRank B)
    {i j : Fin d} (adj : i.val+1 = j.val) :
    gsSq (applyChange B (swapCols i j)) i = gsSq B j + (col B j ⬝ᵥ rationalGS B i)^2 / gsSq B i := by
  let C := applyChange B (swapCols i j)
  have ij : i < j := by change i.val < j.val; omega
  have before (a : Fin d) (lt : a < i) : rationalGS C a = rationalGS B a := by
    apply toE_injective
    rw [rationalGS_spec,rationalGS_spec]
    apply gs_eq_of_prefix_eq
    intro k hk
    rw [show col C k = _ from swap_col B i j k,
      Equiv.swap_apply_of_ne_of_ne (hk.trans_lt lt).ne (hk.trans_lt (lt.trans ij)).ne]
  have cut : Finset.Iio j = insert i (Finset.Iio i) := by
    ext k
    simp only [Finset.mem_Iio,Finset.mem_insert,Fin.lt_def,Fin.ext_iff]
    omega
  have first : col C i = col B j := by rw [show col C i = _ from swap_col B i j i,Equiv.swap_apply_left]
  have vec : rationalGS C i = rationalGS B j + component (rationalGS B i) (col B j) := by
    rw [gs_residual C i,gs_residual B j,Preprocessing.residual,Preprocessing.residual,first,cut,
      Finset.sum_insert (by simp)]
    have sumEq := Finset.sum_congr (s₁ := Finset.Iio i) rfl
      (fun a ha => congrArg (fun v => component v (col B j)) (before a (Finset.mem_Iio.mp ha)))
    rw [sumEq]
    abel
  have orth : rationalGS B j ⬝ᵥ rationalGS B i = 0 := by
    apply Rat.cast_injective (α := ℝ)
    rw [← inner_toE,rationalGS_spec,rationalGS_spec,Rat.cast_zero]
    exact InnerProductSpace.gramSchmidt_orthogonal ℝ _ ij.ne'
  have nz : rationalGS B i ⬝ᵥ rationalGS B i ≠ 0 := by
    simpa only [gsSq,norm_dot] using (gs_pos B h i).ne'
  change normSq (rationalGS C i) = _
  rw [vec]
  simp only [component,gsSq,norm_dot,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,dotProduct_comm (rationalGS B i) (rationalGS B j),
    dotProduct_comm (rationalGS B i) (col B j),orth]
  field_simp
  ring

theorem swap_critical {m d} (B : Mat m d) (h : FullColRank B) (D : ℕ)
    {i j : Fin d} (hit : badPair B = some (i,j)) :
    4 * prefixVolume D (applyChange B (swapCols i j)) (i.val+1) ≤
    3 * prefixVolume D B (i.val+1) := by
  obtain ⟨adj,lt⟩ := bad_adjacent B i j hit
  rw [prefix_succ (applyChange B (swapCols i j)) D i,prefix_succ B D i,
    swap_volume_eq B h D adj i.val i.isLt.le (by omega),swap_height B h adj]
  have factor := mul_nonneg (volume_nonneg B D i.val) (sq_nonneg (D : ℚ))
  have drop := mul_le_mul_of_nonneg_left (show 4 * (gsSq B j +
      (col B j ⬝ᵥ rationalGS B i)^2 / gsSq B i) ≤ 3 * gsSq B i by linarith) factor
  linarith only [drop]

theorem matRead {m d : ℕ} {α : Type} (A : Matrix (Fin m) (Fin d) α) :
    (matrixView A).read = A := matrixView_read A

theorem step_out {m d} (B : Mat m d) (fuel) (U : Change d) :
    let V := combine U (sizeReductionChange (applyChange B U) 0)
    (lllLoop B (fuel+1) U).out = match badPair (applyChange B V) with
      | none => V
      | some (i,j) => (lllLoop B fuel (combine V (swapCols i j))).out := by
  dsimp only
  simp only [lllLoop, matRead, Bind.bind]
  split <;> rfl

theorem combine_unit {d} {U V : Change d} (hU : IsUnit U.det) (hV : IsUnit V.det) :
    IsUnit (combine U V).det := by simpa only [combine, Matrix.det_mul] using hU.mul hV

abbrev reduceChange {m d} (B : Mat m d) (U : Change d) :=
  combine U (sizeReductionChange (applyChange B U) 0)

theorem reduceChange_basis {m d} (B : Mat m d) (U : Change d) :
    applyChange B (reduceChange B U) = reduceSuffix (applyChange B U) 0 :=
  change_combine _ _ _

theorem reduceChange_height {m d} (B : Mat m d) (U : Change d) (i : Fin d) :
    gsSq (applyChange B (reduceChange B U)) i = gsSq (applyChange B U) i := by
  rw [reduceChange_basis]
  apply congrArg normSq
  apply toE_injective
  rw [rationalGS_spec,rationalGS_spec,reduceSuffix_gs]

theorem reduceChange_potential {m d} (B : Mat m d) (U : Change d) (D : ℕ) :
    lllPotential D (applyChange B (reduceChange B U)) = lllPotential D (applyChange B U) := by
  simp only [lllPotential,prefixVolume,reduceChange_height]

theorem step_none {m d} (B : Mat m d) (fuel : ℕ) (U : Change d)
    (e : badPair (applyChange B (reduceChange B U)) = none) :
    (lllLoop B (fuel+1) U).out = reduceChange B U := by
  rw [step_out]
  simp only [reduceChange] at e
  rw [e]

theorem step_some {m d} (B : Mat m d) (fuel : ℕ) (U : Change d) {i j}
    (e : badPair (applyChange B (reduceChange B U)) = some (i,j)) :
    (lllLoop B (fuel+1) U).out = (lllLoop B fuel (combine (reduceChange B U) (swapCols i j))).out := by
  rw [step_out]
  simp only [reduceChange] at e
  rw [e]

theorem initial_basis {m d} (B : Mat m d) : applyChange B 1 = B := by simp [intMatrixRat]

theorem loop_unit {m d} (B : Mat m d) (fuel : ℕ) (U : Change d) (hU : IsUnit U.det) :
    IsUnit (lllLoop B fuel U).out.det := by
  induction fuel generalizing U with
  | zero => exact hU
  | succ fuel ih =>
    rw [step_out]
    have hv := combine_unit hU (sizeReductionChange_isUnit (applyChange B U) 0)
    split
    · exact hv
    · exact ih _ (combine_unit hv (swap_unit _ _))

end ArithmeticProof
open ArithmeticProof

/-- LLL82 §1, (1.20)–(1.24). Products of cleared Gram minors. -/
theorem lll_potential_integral {m d} (B : Mat m d) (h : FullColRank B)
    (U : Change d) (hu : IsUnit U.det) :
    ∃ s : ℕ, 0 < s ∧ lllPotential (denominator B) (applyChange B U) = s := by
  have each (i : Fin d) := prefix_cleared_integer (applyChange B U)
    (fullColRank_mul_intMatrix B h U hu) (denominator B) (i.val+1) i.isLt
    (denominator_positive B) (clear_change B U)
  choose a ha ea using each
  refine ⟨∏ i, a i, Finset.prod_pos (fun i _ => ha i), ?_⟩
  simp only [lllPotential, ea, Nat.cast_prod]

/-- LLL82 §1, swap analysis. Holding the same multiplier across both bases is essential. -/
theorem lll_swap_drop {m d} (B : Mat m d) (h : FullColRank B)
    (D : ℕ) (i j : Fin d) (hit : badPair B = some (i,j)) :
    4 * lllPotential D (applyChange B (swapCols i j)) ≤ 3 * lllPotential D B := by
  let C := applyChange B (swapCols i j)
  have adj := (bad_adjacent B i j hit).1
  let t := Finset.univ.erase i
  have rest : (∏ a ∈ t, prefixVolume D C (a.val+1)) = ∏ a ∈ t, prefixVolume D B (a.val+1) := by
    apply Finset.prod_congr rfl
    intro a ha
    have ne : a.val ≠ i.val := fun e => (Finset.mem_erase.mp ha).1 (Fin.ext e)
    exact swap_volume_eq B h D adj _ a.isLt (by omega)
  have fac (A : Mat m d) : lllPotential D A =
      prefixVolume D A (i.val+1) * ∏ a ∈ t, prefixVolume D A (a.val+1) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  change 4 * lllPotential D C ≤ _
  rw [fac C,fac B,rest,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (swap_critical B h D hit)
    (Finset.prod_nonneg fun _ _ => volume_nonneg _ _ _)

namespace ArithmeticProof

def Done {m d} (B : Mat m d) (U : Change d) : Prop :=
  badPair (applyChange B U) = none ∧ SizeReduced (applyChange B U)

theorem next_bound {m d} (B : Mat m d) (h : FullColRank B) (U : Change d)
    (hu : IsUnit U.det) (fuel : ℕ) (i j : Fin d)
    (hit : badPair (applyChange B (reduceChange B U)) = some (i,j))
    (cap : lllPotential (denominator B) (applyChange B U) < (4/3 : ℚ)^(fuel+1)) :
    lllPotential (denominator B) (applyChange B (combine (reduceChange B U) (swapCols i j))) <
      (4/3 : ℚ)^fuel := by
  let V := reduceChange B U
  have hv : IsUnit V.det := combine_unit hu (sizeReductionChange_isUnit (applyChange B U) 0)
  have drop := lll_swap_drop (applyChange B V) (fullColRank_mul_intMatrix B h V hv)
    (denominator B) i j hit
  rw [change_combine B (reduceChange B U) (swapCols i j)]
  change 4 * lllPotential (denominator B) (applyChange (applyChange B (reduceChange B U))
    (swapCols i j)) ≤ 3 * lllPotential (denominator B) (applyChange B (reduceChange B U)) at drop
  rw [reduceChange_potential] at drop
  rw [pow_succ] at cap
  linarith only [cap,drop]

theorem loop_done {m d} (B : Mat m d) (h : FullColRank B) (fuel : ℕ)
    (U : Change d) (hu : IsUnit U.det)
    (cap : lllPotential (denominator B) (applyChange B U) < (4/3 : ℚ)^fuel) :
    Done B (lllLoop B fuel U).out := by
  induction fuel generalizing U with
  | zero =>
    obtain ⟨s,pos,eq⟩ := lll_potential_integral B h U hu
    rw [eq,pow_zero] at cap
    exact (not_lt_of_ge (by exact_mod_cast (Nat.succ_le_of_lt pos)) cap).elim
  | succ fuel ih =>
    let V := reduceChange B U
    have hv : IsUnit V.det := combine_unit hu (sizeReductionChange_isUnit (applyChange B U) 0)
    cases ret : badPair (applyChange B V) with
    | none =>
      rw [step_none B fuel U ret]
      refine ⟨ret,?_⟩
      rw [reduceChange_basis]
      exact reduceSuffix_sizeReduced (applyChange B U) 0 (by intros; omega)
    | some pair =>
      obtain ⟨i,j⟩ := pair
      rw [step_some B fuel U ret]
      exact ih (combine V (swapCols i j)) (combine_unit hv (swap_unit i j))
        (next_bound B h U hu fuel i j ret cap)

/-- Four swaps reduce the potential by more than a factor of two. -/
theorem initial_bound (P : ℚ) (s : ℕ) (eq : P = s) :
    P < (4/3 : ℚ)^(4 * (P.num.natAbs.size + 1)) := by
  rw [eq,pow_mul]
  simp only [Rat.num_natCast,Int.natAbs_natCast]
  calc
    (s : ℚ) < 2^s.size := by exact_mod_cast Nat.lt_size_self s
    _ ≤ 2^(s.size+1) := by rw [pow_succ]; linarith [show (0 : ℚ) ≤ 2^s.size by positivity]
    _ ≤ ((4/3 : ℚ)^4)^(s.size+1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _

end ArithmeticProof

/-- LLL82 §1, termination and (1.5). -/
theorem lll_stops {m d} (B : Mat m d) (h : FullColRank B) :
    badPair (applyChange B (lll B).out) = none ∧ SizeReduced (applyChange B (lll B).out) := by
  let P := lllPotential (denominator B) B
  let fuel := 4 * (P.num.natAbs.size+1)
  obtain ⟨s,_,eq⟩ := lll_potential_integral B h 1 (by simp)
  rw [initial_basis] at eq
  change Done B (lllLoop B fuel 1).out
  apply loop_done B h fuel 1 (by simp)
  rw [initial_basis]
  exact initial_bound P s eq

namespace ArithmeticProof

end ArithmeticProof

/-- LLL82 §1, elementary column operations (also on the fuel boundary). -/
theorem lll_unit {m d} (B : Mat m d) : IsUnit (lll B).out.det := by
  let fuel := 4 * ((lllPotential (denominator B) B).num.natAbs.size + 1)
  change IsUnit (lllLoop B fuel 1).out.det
  exact loop_unit B fuel 1 (by simp)

namespace ArithmeticProof

end ArithmeticProof

/-- ALNS20 §2.1, intrinsic rectangular dual, expressed by its rational pairings. -/
theorem dual_formula {m d} (B : Mat m d) (h : FullColRank B) :
    dual B = B * (B.transpose * B)⁻¹ := by
  choose x hx using fun i => (dual_column B h i).1
  let X : Mat d d := fun a i => x i a
  have cols : dual B = B * X := by
    ext r i
    exact (congrFun (hx i) r).symm
  have paired : B.transpose * dual B = 1 := by
    ext i j
    change col B i ⬝ᵥ col (dual B) j = _
    rw [dotProduct_comm,(dual_column B h j).2,Matrix.one_apply]
    by_cases e : i = j
    · simp [e]
    · simp [e,Ne.symm e]
  rw [cols,← Matrix.mul_assoc] at paired
  rw [cols,Matrix.inv_eq_right_inv paired]

namespace ArithmeticProof

end ArithmeticProof

end LinftySVP.Layered.Main.C5
