import ExactCVP.ReleaseMixedRadixInput

/-!
# A prepared integer loop with exact scan accounting

The input to the online pass consists of cleared affine rows, the mixed
radices, and a cleared rectangular scoring problem. Weights count visits
to loop bodies. They can be set independently, including to zero, and
are not machine instruction times.
-/

namespace CVPRelease.MixedRadix

open Spec CVPBase.Distance
open Tiny (leafCount window Table tab)
open CenterBits (dotDen dotNum)

variable {m n : ℕ}

structure Weights where
  candidate : ℕ
  digit : ℕ
  centerCell : ℕ
  scoreRow : ℕ
  scoreCell : ℕ
  comparison : ℕ

def digitWork (w : Weights) (n : ℕ) := w.digit + n * w.centerCell
def rowWork (w : Weights) (n : ℕ) := w.scoreRow + n * w.scoreCell

def candidateWork (w : Weights) (m n : ℕ) :=
  w.candidate + n * digitWork w n + m * rowWork w n

def scanWork (w : Weights) (m n : ℕ) :=
  leafCount n * candidateWork w m n + (leafCount n - 1) * w.comparison

/-- Sum both the signed terms and their visit counts. -/
def countedSum (f : Fin n → ℤ × ℕ) : ℤ × ℕ :=
  (List.ofFn f).foldr (fun p q => (p.1 + q.1, p.2 + q.2)) (0,0)

theorem countedSum_eq (f : Fin n → ℤ × ℕ) (c : ℕ) (hc : ∀ i, (f i).2 = c) :
    countedSum f = (∑ i, (f i).1, n * c) := by
  induction n with
  | zero => simp [countedSum]
  | succ n ih =>
    rw [countedSum, List.ofFn_succ, List.foldr_cons, Fin.sum_univ_succ]
    have h := ih (fun i => f i.succ) (fun i => hc i.succ)
    unfold countedSum at h
    rw [h, Nat.succ_mul, Nat.add_comm (n*c), hc]

def countedDot (c : ℕ) (x y : Coeff n) : ℤ × ℕ :=
  countedSum fun j => (x j * y j, c)

theorem countedDot_eq (c : ℕ) (x y : Coeff n) :
    countedDot c x y = (∑ j, x j * y j, n * c) :=
  countedSum_eq _ c (fun _ => rfl)

structure CenterRow (n : ℕ) where
  divisor : ℕ
  radius : ℕ
  denominator : ℕ
  constant : ℤ
  coeff : Coeff n

def prepareRow (A : Basis m n) (t : Fin m → ℚ) (g : Table m n) (i : Fin n) :
    CenterRow n :=
  let b := Tiny.coordQ g i t
  let f := tab Tiny.zeroQ (row A g i)
  let D := dotDen b f
  ⟨leafCount i.val,window i.val,D,clear D b,tab 0 (fun j => clear D (f j))⟩

structure Prepared (m n : ℕ) where
  centers : Fin n → CenterRow n
  matrix : Fin m → Coeff n
  target : Fin m → ℤ

def prepare (A : Basis m n) (t : Fin m → ℚ) (g : Table m n) : Prepared m n :=
  let D := scale A t
  let empty := fun _ : Fin n => (0 : ℤ)
  ⟨tab ⟨1,1,1,0,empty⟩ (prepareRow A t g),
    tab empty (fun i => tab 0 (fun j => clear D (A i j))),
    tab 0 (fun i => clear D (t i))⟩

variable (w : Weights) (P : Prepared m n) (A : Basis m n) (t : Fin m → ℚ) (g : Table m n)

/-- The first component is the coefficient to write, including its digit offset. -/
def cell (b : CenterRow n) (z : Coeff n) (u : ℕ) : ℤ × ℕ :=
  let s := countedDot w.centerCell z b.coeff
  (roundRatio (b.constant - s.1) b.denominator + (↑(u / b.divisor) : ℤ) - b.radius,
    w.digit + s.2)

theorem cell_eq (i : Fin n) (z : Coeff n) (u : ℕ) :
    cell w (prepareRow A t g i) z u =
      (Tiny.roundQ (Tiny.center A t g i z) + (↑(u / leafCount i.val) : ℤ) - window i.val,
        digitWork w n) := by
  rw [← rounded_eq]
  simp only [cell, countedDot_eq, prepareRow, Tiny.tab_eq, rounded, CenterBits.dotNum_eq,
    digitWork]

/-- The integer decoder has no rational operations inside its countdown. -/
def integerLoop : ℕ → Coeff n → ℕ → ℕ → Coeff n × ℕ
  | 0, z, _, used => (z,used)
  | k+1, z, u, used =>
    if h : k < n then
      let i : Fin n := ⟨k,h⟩
      let b := P.centers i
      let v := cell w b z u
      integerLoop k (Function.update z i v.1) (u % b.divisor) (used + v.2)
    else (z,used)

theorem integerLoop_eq (k : ℕ) (hk : k ≤ n) (z : Coeff n) (u used : ℕ) :
    integerLoop w (prepare A t g) k z u used =
      (descend A t g k z u, used + k * digitWork w n) := by
  induction k generalizing z u used with
  | zero => simp [integerLoop,descend]
  | succ k ih =>
    have rows : (prepare A t g).centers = prepareRow A t g := Tiny.tab_eq ..
    simp only [integerLoop, descend, dite_eq_left (show k < n from hk), rows,
      cell_eq, ih (by omega), Nat.succ_mul]
    rw [Nat.add_right_comm used, Nat.add_assoc]
    rfl

def integerScore (z : Coeff n) : ℤ × ℕ :=
  countedSum fun i =>
    let s := countedDot w.scoreCell (P.matrix i) z
    let d := s.1 - P.target i
    (d * d, w.scoreRow + s.2)

theorem integerScore_eq (z : Coeff n) :
    integerScore w (prepare A t g) z = (score A t (scale A t) z, m * rowWork w n) := by
  rw [integerScore, countedSum_eq _ (rowWork w n) (by intro i; rw [countedDot_eq]; rfl)]
  rw [score, ← List.sum_eq_foldr, List.sum_ofFn]
  simp only [countedDot_eq,prepare,Tiny.tab_eq,residual_eq]

def visit (i : ℕ) : Winner n × ℕ :=
  let x := integerLoop w P n (fun _ => 0) i w.candidate
  let s := integerScore w P x.1
  (⟨i,s.1,x.1⟩,x.2 + s.2)

theorem visit_eq (i : ℕ) :
    visit w (prepare A t g) i = (record A t g (scale A t) i, candidateWork w m n) := by
  rw [visit, integerLoop_eq _ _ _ _ _ le_rfl, integerScore_eq]
  rfl

def online : ℕ → ℕ → Winner n → ℕ → Winner n × ℕ
  | 0, _, p, used => (p,used)
  | r+1, i, p, used =>
    let q := visit w P i
    online r (i+1) (if q.1.value < p.value then q.1 else p) (used + q.2 + w.comparison)

theorem online_eq (r i : ℕ) (p : Winner n) (used : ℕ) :
    online w (prepare A t g) r i p used =
      (scan A t g (scale A t) r i p, used + r * candidateWork w m n + r * w.comparison) := by
  induction r generalizing i p used with
  | zero => simp [online,scan]
  | succ r ih =>
    simp only [online, visit_eq, ih, scan]
    congr 1
    ring

def exhaustive : Winner n × ℕ :=
  let p := visit w P 0
  online w P (leafCount n - 1) 1 p.1 p.2

/-- Exact scan count for any assignment of nonnegative weights. Unit
weights at one position isolate the corresponding loop count. -/
theorem exhaustive_eq :
    exhaustive w (prepare A t g) = (winner A t g, scanWork w m n) := by
  rw [exhaustive, visit_eq, online_eq]
  change (_, candidateWork w m n + _ + _) = (_, _)
  rw [scanWork, Nat.add_comm (candidateWork w m n), ← Nat.succ_mul,
    show (leafCount n - 1).succ = leafCount n by have := count_pos n; omega]
  rfl

#print axioms countedSum
#print axioms prepare
#print axioms integerLoop
#print axioms integerScore
#print axioms exhaustive
#print axioms scanWork
#print axioms countedSum_eq
#print axioms countedDot_eq
#print axioms cell_eq
#print axioms integerScore_eq
#print axioms visit_eq
#print axioms online_eq
#print axioms integerLoop_eq
#print axioms exhaustive_eq

end CVPRelease.MixedRadix
