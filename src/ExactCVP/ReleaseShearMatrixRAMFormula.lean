import ExactCVP.ReleaseShearMatrixRAMStore

/-! # Address separation and signed diagonal arithmetic -/

namespace CVPRelease.ShearMatrixRAM

open CVP.BinaryFiber CVP.CircleKeys
open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun Observed Log)
open Chunks (Access Follows indirect blockLog)

variable {a : Request} {W : Window} {s u : Memory}

def pos {n : ℕ} (i j : Fin n) := i.val*n + j.val

theorem pos_inj {n : ℕ} {i j r c : Fin n} (e : pos i j = pos r c) :
    i = r ∧ j = c := by
  have eq : finProdFinEquiv (i,j) = finProdFinEquiv (r,c) := by
    apply Fin.ext
    rw [RSA.RAM.Lib.Matrix.pos_eq, RSA.RAM.Lib.Matrix.pos_eq]
    exact e
  exact Prod.mk.inj (finProdFinEquiv.injective eq)

theorem Request.cross_inj (a : Request) : Function.Injective a.cross := by
  intro i j e
  rw [cross_eq, cross_eq] at e
  have step := pos_inj (i := i.divNat.castAdd a.m) (j := i.modNat.natAdd a.rows)
    (r := j.divNat.castAdd a.m) (c := j.modNat.natAdd a.rows) e
  have er : i.divNat.val = j.divNat.val := congrArg (Fin.val (n := a.n)) step.1
  have ec : a.rows + i.modNat.val = a.rows + j.modNat.val := congrArg Fin.val step.2
  exact Fin.ext ((Edge.flat_index i).symm.trans (by
    rw [er,Nat.add_left_cancel ec,Edge.flat_index]))

theorem in_range {p n i : ℕ} (hi : i < n) : p+i ∈ rg p n := by rw [mem_rg]; omega

theorem square_free {p n k j : ℕ} (sep : Disjoint (rg a.mat a.cells) (rg p n))
    (hk : k < a.cells) (hj : j < n) : a.mat+k ≠ p+j := by
  intro eq
  exact Finset.disjoint_left.mp sep (in_range hk) (eq.symm ▸ in_range hj)

def diagPlan (a : Request) : Plan a.n :=
  ⟨fun i => a.mat+pos i i, fun i => a.diag+i.val, a.D⟩

def liftPlan (a : Request) : Plan a.area :=
  ⟨fun i => a.mat+a.cross i, fun i => a.lift+i.val, a.digit⟩

theorem diag_legal (l : Layout a W) : Legal a (diagPlan a) := by
  refine ⟨fun i => in_square (Edge.flat_bound i i),
    fun i => Finset.mem_union_left _ (Finset.mem_union_right _ (in_range i.isLt)), ?_⟩
  intro i j ne
  exact ⟨fun eq => ne (pos_inj (Nat.add_left_cancel eq)).1,
    square_free l.md (Edge.flat_bound i i) j.isLt,
    (square_free l.md (Edge.flat_bound j j) i.isLt).symm,
    fun eq => ne (Fin.ext (Nat.add_left_cancel eq))⟩

theorem lift_legal (l : Layout a W) : Legal a (liftPlan a) := by
  refine ⟨fun i => in_square (a.cross_lt i),
    fun i => Finset.mem_union_right _ (in_range i.isLt), ?_⟩
  intro i j ne
  exact ⟨fun eq => ne (a.cross_inj (Nat.add_left_cancel eq)),
    square_free l.mb (a.cross_lt i) j.isLt,
    (square_free l.mb (a.cross_lt j) i.isLt).symm,
    fun eq => ne (Fin.ext (Nat.add_left_cancel eq))⟩

/-- For a cut between zero and n, the Euclidean quotient is a signed
indicator. It is evaluated only when the scan has a valid index. -/
def flag {n : ℕ} (i : Fin n) (x : ℕ) : ℤ := ((i.val : ℤ)-x)/n

theorem flag_eq {n x : ℕ} (i : Fin n) (hx : x ≤ n) :
    flag i x = if i.val < x then -1 else 0 := by
  have hn : (0 : ℤ) < n := by have := i.isLt; omega
  unfold flag
  split
  · have lo : ¬((i.val : ℤ)-x)/(n : ℤ) < -1 := by
      rw [Int.ediv_lt_iff_lt_mul hn, neg_one_mul]
      omega
    have hi : ((i.val : ℤ)-x)/(n : ℤ) < 0 := by
      rw [Int.ediv_lt_iff_lt_mul hn,zero_mul]
      omega
    omega
  · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

theorem flag_bits {n x : ℕ} (i : Fin n) (hx : x ≤ n) : bits (flag i x) ≤ 1 := by
  rw [flag_eq i hx]
  split <;> decide

theorem diag_eq (a : Request) (i : Fin a.n) :
    1 - flag i a.rows * (a.power-1) - flag i a.cut * a.power = a.D i := by
  have hr : a.rows ≤ a.n := Nat.le_add_right ..
  rw [flag_eq i hr,flag_eq i (a.cut_le.trans hr)]
  unfold Request.D Request.T
  cases i using Fin.addCases with
  | left i =>
    rw [Shear.T_left_left, ite_eq_left rfl, Fin.val_castAdd, ite_eq_left i.isLt]
    simp only [visits, count, Request.power, Request.exponent, Request.cut,
      Nat.cast_pow, Nat.cast_ofNat]
    by_cases h : i.val < blocks a.J % 15 * a.d <;> simp [h, pow_succ]; ring
  | right j =>
    rw [Shear.T_right_right, ite_eq_left rfl, Fin.val_natAdd]
    have := a.cut_le
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    ring

theorem diag_bits (l : Layout a W) (i : Fin a.n) :
    bits (a.D i) ≤ (W.env 0).width := by
  apply (ShearRAM.shear_word a.M a.J i i).trans
  unfold ShearRAM.shearBits
  have := l.wide
  omega

end CVPRelease.ShearMatrixRAM

