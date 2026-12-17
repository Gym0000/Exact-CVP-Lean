module

public import RSA.Skeleton.Interface
public import RSA.Core.Homogeneous
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Model-layer data for the core components. Polynomials are
coefficient lists with the constant term first; bivariate relations are tables
whose `i`-th row lists the coefficients of `z^i y^j` for `j = 0, 1, …`.
Interpretations into Mathlib polynomials are used only in specifications.
`Price` envelopes are composed explicitly so that every cost bound is a
concrete monomial `coeff * (x+1)^degree`. -/

public section

namespace RSA.Skeleton

open RSA.Core

/-! ## Price algebra -/

theorem Price.eval_mono (p : Price) {x y : ℕ} (h : x ≤ y) : p.eval x ≤ p.eval y :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem Price.one_le_eval_succ (p : Price) (x : ℕ) : p.coeff ≤ p.eval x :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos x))

/-- `q ∘ p` as a single monomial envelope. -/
@[expose] def Price.comp (q p : Price) : Price :=
  ⟨q.coeff * (p.coeff + 1) ^ q.degree, p.degree * q.degree⟩

theorem Price.eval_comp (q p : Price) (x : ℕ) : q.eval (p.eval x) ≤ (q.comp p).eval x := by
  have h1 : 1 ≤ (x+1) ^ p.degree := Nat.one_le_pow _ _ (by omega)
  have h : p.eval x + 1 ≤ (p.coeff + 1) * (x+1) ^ p.degree := by
    simp only [Price.eval, Nat.add_mul, one_mul]; omega
  calc q.eval (p.eval x) = q.coeff * (p.eval x + 1) ^ q.degree := rfl
    _ ≤ q.coeff * ((p.coeff + 1) * (x+1) ^ p.degree) ^ q.degree :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = (q.comp p).eval x := by
        simp only [Price.comp, Price.eval, mul_pow, ← pow_mul]; ring

@[expose] def Price.add (p q : Price) : Price := ⟨p.coeff + q.coeff, max p.degree q.degree⟩

theorem Price.eval_add (p q : Price) (x : ℕ) : p.eval x + q.eval x ≤ (p.add q).eval x := by
  have hp := Nat.pow_le_pow_right (Nat.succ_pos x) (le_max_left p.degree q.degree)
  have hq := Nat.pow_le_pow_right (Nat.succ_pos x) (le_max_right p.degree q.degree)
  simp only [Price.eval, Price.add, Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hq)

@[expose] def Price.mul (p q : Price) : Price := ⟨p.coeff * q.coeff, p.degree + q.degree⟩

theorem Price.eval_mul (p q : Price) (x : ℕ) : p.eval x * q.eval x = (p.mul q).eval x := by
  simp only [Price.eval, Price.mul, pow_add]; ring

/-- The identity envelope `x+1`. -/
@[expose] def Price.id : Price := ⟨1, 1⟩

theorem Price.le_eval_id (x : ℕ) : x ≤ Price.id.eval x := by simp [Price.id, Price.eval]

@[expose] def Price.const (c : ℕ) : Price := ⟨c, 0⟩

theorem Price.eval_const (c x : ℕ) : (Price.const c).eval x = c := by simp [Price.const, Price.eval]

/-- `p` dominates `q` pointwise when both coefficient and degree are larger. -/
theorem Price.eval_le_of_le {p q : Price} (hc : p.coeff ≤ q.coeff) (hd : p.degree ≤ q.degree)
    (x : ℕ) : p.eval x ≤ q.eval x :=
  Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos x) hd)

theorem Price.eval_join_left (p q : Price) (x : ℕ) : p.eval x ≤ (p.join q).eval x :=
  Price.join_left p q x

theorem Price.eval_join_right (p q : Price) (x : ℕ) : q.eval x ≤ (p.join q).eval x :=
  Price.join_right p q x

/-! ## Words, lists and sizes -/

/-- Bit size of an integer word, at least one. -/
@[expose] def zsize (z : ℤ) : ℕ := z.natAbs.size + 1

/-- Bit size of a canonical rational (numerator and positive denominator). -/
@[expose] def qsize (q : ℚ) : ℕ := q.num.natAbs.size + q.den.size + 1

@[expose] def polySize (l : List ℤ) : ℕ := (l.map zsize).sum + 1

@[expose] def tableSize (t : List (List ℤ)) : ℕ := (t.map polySize).sum + 1

@[expose] def ratsSize (l : List ℚ) : ℕ := (l.map qsize).sum + 1

@[expose] def vecSize {n : ℕ} (z : Fin n → ℤ) : ℕ := ((List.ofFn z).map zsize).sum + 1

theorem one_le_zsize (z : ℤ) : 1 ≤ zsize z := Nat.le_add_left _ _

theorem natAbs_size_le_zsize (z : ℤ) : z.natAbs.size ≤ zsize z := Nat.le_succ _

theorem le_sum_of_mem {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.sum :=
  List.le_sum_of_mem h

theorem zsize_le_polySize {l : List ℤ} {z : ℤ} (h : z ∈ l) : zsize z ≤ polySize l :=
  (le_sum_of_mem (List.mem_map_of_mem h)).trans (Nat.le_succ _)

theorem polySize_le_tableSize {t : List (List ℤ)} {l : List ℤ} (h : l ∈ t) :
    polySize l ≤ tableSize t :=
  (le_sum_of_mem (List.mem_map_of_mem h)).trans (Nat.le_succ _)

theorem qsize_le_ratsSize {l : List ℚ} {q : ℚ} (h : q ∈ l) : qsize q ≤ ratsSize l :=
  (le_sum_of_mem (List.mem_map_of_mem h)).trans (Nat.le_succ _)

theorem length_le_sum_of_one_le {α} (f : α → ℕ) (hf : ∀ a, 1 ≤ f a) (l : List α) :
    l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; have := hf a; omega

theorem length_le_tableSize (t : List (List ℤ)) : t.length ≤ tableSize t :=
  (length_le_sum_of_one_le polySize (fun _ => Nat.le_add_left _ _) t).trans (Nat.le_succ _)

theorem length_le_ratsSize (l : List ℚ) : l.length ≤ ratsSize l :=
  (length_le_sum_of_one_le qsize (fun _ => Nat.le_add_left _ _) l).trans (Nat.le_succ _)

theorem length_le_polySize (l : List ℤ) : l.length ≤ polySize l :=
  (length_le_sum_of_one_le zsize one_le_zsize l).trans (Nat.le_succ _)

/-! ## Interpretations (specifications only) -/

/-- Integer polynomial with constant term first. -/
@[expose] noncomputable def polyZ : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: l => Polynomial.C a + Polynomial.X * polyZ l

/-- The same coefficients read over `ℚ`. -/
@[expose] noncomputable def polyQ (l : List ℤ) : Polynomial ℚ := (polyZ l).map (Int.castRingHom ℚ)

/-- One row `∑ c_j y^j` of a bivariate table (variable `1` of `ZYPoly` is `y`). -/
@[expose] noncomputable def rowY : List ℤ → ZYPoly
  | [] => 0
  | c :: l => MvPolynomial.C c + MvPolynomial.X 1 * rowY l

/-- `∑ᵢ zⁱ (row i)` (variable `0` of `ZYPoly` is `z`). -/
@[expose] noncomputable def tableZY : List (List ℤ) → ZYPoly
  | [] => 0
  | row :: rows => rowY row + MvPolynomial.X 0 * tableZY rows

/-- Rectangle coordinates as a polynomial in `y` over `ℚ[z]`, the ring of `RSA.Elimination`. -/
@[expose] noncomputable def toPP : ZYPoly →+* Polynomial (Polynomial ℚ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (Polynomial.C.comp (Int.castRingHom ℚ)))
    ![Polynomial.C Polynomial.X, Polynomial.X]

/-- A rational `z = x/d` read as the candidate pair `(x, d)`. -/
@[expose] def rootCand (r : ℚ) : ℕ × ℕ := (r.num.toNat, r.den)

/-- Integer candidate pairs of the transition enumeration, read as naturals. -/
@[expose] def natPair (p : ℤ × ℤ) : ℕ × ℕ := (p.1.toNat, p.2.toNat)

/-- The constant term of a coefficient list. -/
@[expose] def head0 : List ℤ → ℤ
  | [] => 0
  | a :: _ => a

theorem head0_eq_coeff_zero (l : List ℤ) : head0 l = (polyZ l).coeff 0 := by
  cases l with
  | nil => simp [head0, polyZ]
  | cons a l => simp [head0, polyZ]

end RSA.Skeleton
