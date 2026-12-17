import ExactCVP.ReleaseTinyTransport

/-!
# Computational primitives for exact rational tables

The program uses the public rational type. Its constructor accepts a checked
positive, coprime representation. The two checks after cancellation always
succeed for a nonzero denominator. Division by zero follows Lean's convention.
-/

namespace CVPRelease.Tiny

variable {m n : ℕ}

def zeroQ : ℚ := ⟨0, 1, by decide, by decide⟩

def fraction (a : ℤ) (b : ℕ) : ℚ :=
  if b = 0 then zeroQ else
    let g := Nat.gcd b a.natAbs
    let c := a / (g : ℤ)
    let d := b / g
    if hd : d ≠ 0 then
      if hc : Nat.gcd c.natAbs d = 1 then ⟨c, d, hd, hc⟩ else zeroQ
    else zeroQ

def integerQ (a : ℤ) := fraction a 1

def addQ (x y : ℚ) :=
  fraction (x.num * y.den + y.num * x.den) (x.den * y.den)

def subQ (x y : ℚ) :=
  fraction (x.num * y.den - y.num * x.den) (x.den * y.den)

def mulQ (x y : ℚ) := fraction (x.num * y.num) (x.den * y.den)

def invQ (x : ℚ) :=
  match x.num with
  | .ofNat d => fraction x.den d
  | .negSucc d => fraction (-(x.den : ℤ)) (d+1)

def divQ (x y : ℚ) := mulQ x (invQ y)

def roundQ (x : ℚ) := (addQ x (fraction 1 2)).floor

def sumQ (f : Fin n → ℚ) := (List.ofFn f).foldr addQ zeroQ

def dotQ (x y : Fin m → ℚ) := sumQ fun r => mulQ (x r) (y r)

theorem zeroQ_eq : zeroQ = 0 := rfl

theorem fraction_eq (a : ℤ) (b : ℕ) : fraction a b = mkRat a b := by
  have hd := (mkRat a b).den_nz
  have hc := (mkRat a b).reduced
  by_cases h : b = 0
  · rw [fraction, ite_eq_left h, zeroQ_eq, h, Rat.mkRat_eq_div]
    simp
  simp only [Rat.num_mkRat, Rat.den_mkRat, ite_eq_right h] at hd hc
  unfold fraction
  simp only [ite_eq_right h, dite_eq_left hd, dite_eq_left (show Nat.gcd _ _ = 1 from hc)]
  apply Rat.ext <;> simp only [Rat.num_mkRat, Rat.den_mkRat, ite_eq_right h]

theorem integerQ_eq (a : ℤ) : integerQ a = (a : ℚ) := by
  simp [integerQ, fraction_eq, Rat.mkRat_eq_div]

theorem addQ_eq (x y : ℚ) : addQ x y = x + y := by
  rw [addQ, fraction_eq, Rat.add_def, Rat.normalize_eq_mkRat]

theorem subQ_eq (x y : ℚ) : subQ x y = x - y := by
  rw [subQ, fraction_eq, Rat.sub_def, Rat.normalize_eq_mkRat]

theorem mulQ_eq (x y : ℚ) : mulQ x y = x * y := by
  rw [mulQ, fraction_eq, Rat.mul_def, Rat.normalize_eq_mkRat]

theorem invQ_eq (x : ℚ) : invQ x = x⁻¹ := by
  rw [invQ, Rat.inv_def]
  cases x.num with
  | ofNat d => exact (fraction_eq _ d).trans (Rat.divInt_ofNat _ d).symm
  | negSucc d =>
    change fraction _ (d+1) = Rat.divInt _ (-((d+1 : ℕ) : ℤ))
    rw [fraction_eq, Rat.divInt_neg, Rat.divInt_ofNat]

theorem divQ_eq (x y : ℚ) : divQ x y = x / y := by
  rw [divQ, mulQ_eq, invQ_eq, Rat.div_def]

theorem roundQ_eq (x : ℚ) : roundQ x = round x := by
  rw [roundQ, addQ_eq, fraction_eq, Rat.mkRat_eq_div, round_eq]
  norm_num
  rfl

theorem sumQ_eq (f : Fin n → ℚ) : sumQ f = ∑ i, f i := by
  rw [sumQ, zeroQ_eq, show addQ = (· + ·) from funext fun x => funext (addQ_eq x),
    ← List.sum_eq_foldr, List.sum_ofFn]

theorem dotQ_eq (x y : Fin m → ℚ) : dotQ x y = dotProduct x y := by
  simp only [dotQ, sumQ_eq, mulQ_eq, dotProduct]

/-- Total list indexing for materialized tables. -/
def lookup {α : Type} (d : α) : ℕ → List α → α
  | 0, a :: _ => a
  | k+1, _ :: xs => lookup d k xs
  | _, [] => d

/-- Index a list containing one value per entry of a finite function. -/
def tab {α : Type} (d : α) (f : Fin n → α) : Fin n → α :=
  let xs := List.ofFn f
  fun i => lookup d i.val xs

theorem tab_eq {α : Type} (d : α) (f : Fin n → α) : tab d f = f := by
  funext i
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [tab, List.ofFn_succ]
      rfl
    · rw [tab, List.ofFn_succ]
      exact ih (fun j => f j.succ) j

theorem lookup_ofFn {α : Type} (d : α) (f : Fin n → α) (i : Fin n) :
    lookup d i.val (List.ofFn f) = f i := congrFun (tab_eq d f) i

#print axioms push
#print axioms fraction
#print axioms divQ
#print axioms roundQ
#print axioms dotQ
#print axioms tab

end CVPRelease.Tiny

