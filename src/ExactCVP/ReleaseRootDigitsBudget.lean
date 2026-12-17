import ExactCVP.ReleaseRootDigitsForest

/-!
# Fixed polynomials for one return and for a projected chain

J counts the root digit. The window adds at most J bits to the variance width.
The uniform bound eliminates J using the range of the finite search.
For a chain, the projected data keep one common determinant bound and
the variance changes by a bounded amount on each descent.
-/

namespace CVPRelease.RootDigits

open CVP.Parameters
open Spec (Basis)

variable {m l n W V J m' l' n' W' V' J' a : ℕ}

theorem increment_eq (m l n W V J : ℕ) :
    let E := l + (l+1)*W + J + 1
    let G := (l+1)^2 + (l+1)*(m + 2*((m*(l+1)+1)*E)) + 1
    let H := (m+1)*(G+E+1) + (V+J) + G
    increment m l n W V J = l^2 + 2*(l+1)*H + l*n^3 + 5*l + 2 + J := by
  simp only [increment, LevelBits.growth_eq, LevelBits.H_eq, ProjectionBits.poly_eq, Nat.pow_eq]

theorem increment_mono (hm : m ≤ m') (hl : l ≤ l') (hn : n ≤ n') (hw : W ≤ W')
    (hv : V ≤ V') (hj : J ≤ J') :
    increment m l n W V J ≤ increment m' l' n' W' V' J' := by
  have bound := LevelBits.H_mono hm hl hw (Nat.add_le_add hv hj) hj
  simp only [increment, LevelBits.growth_eq, Nat.pow_eq]
  gcongr

/-- A seventh-degree majorant when the actual depth is used. -/
theorem increment_le (m l n W V J : ℕ) :
    increment m l n W V J ≤ 64 * (m+l+n+W+V+J+1)^7 := by
  let D := m+l+n+W+V+J
  calc
    _ ≤ increment D D D D D D := increment_mono (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    _ ≤ 64 * (D+1)^7 := by
      rw [increment_eq]
      ring_nf
      omega

/-- The finite search has at most n cubed candidates, also at zero. -/
theorem log_le (n : ℕ) : ell n ≤ n := by
  apply Nat.clog_le_of_le_pow
  cases n with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [pow_succ, Nat.mul_comm 2]
    exact Nat.mul_le_mul_right 2 Nat.lt_two_pow_self

def depthCap (n : ℕ) : ℕ := 24 * Nat.pow n 4

theorem depth_le (A : Basis m l) (Q : ℚ) (hn : 0 < n) :
    24 * Regime.logarithm n * (Projector.step A Q n).index - 1 + 1 ≤ depthCap n := by
  rw [levels A Q hn]
  exact (Pick.depth_le_maxDepth (n := n) (Pick.choose_min (Projector.squares A) Q hn).2.1).trans
    (Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left (log_le n) 4))

/-- Uniform in the cut, the chosen index, all coefficients of the child,
both count parameters and all tape outcomes. -/
def budget (m l n W V : ℕ) : ℕ := increment m l n W V (depthCap n)

theorem budget_mono (hm : m ≤ m') (hl : l ≤ l') (hn : n ≤ n') (hw : W ≤ W')
    (hv : V ≤ V') : budget m l n W V ≤ budget m' l' n' W' V' :=
  increment_mono hm hl hn hw hv (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 4))

theorem budget_le (m l n W V : ℕ) :
    budget m l n W V ≤ 128 * (m+l+n+W+V+1)^9 := by
  let D := m+l+n+W+V
  calc
    _ ≤ budget D D D D D := budget_mono (by omega) (by omega) (by omega) (by omega) (by omega)
    _ ≤ 128 * (D+1)^9 := by
      simp only [budget, depthCap, Nat.pow_eq, increment_eq]
      ring_nf
      omega

/-- Cost in bits of one variance update, including the squared-length
alternative from the first remaining column. -/
def rise (n : ℕ) : ℕ := depthCap n + 4*n + 4

theorem growth_le (n : ℕ) : Spine.growth n ≤ rise n := by
  rw [Spine.growth_eq, rise, depthCap, Nat.pow_eq]
  have h := log_le n
  gcongr

/-- Variance budget after at most `a` updates. -/
def variance (m l n W V a : ℕ) : ℕ :=
  V + ProjectionBits.poly m l W + a * rise n

theorem variance_succ (m l n W V a : ℕ) :
    variance m l n W V a + Spine.growth n ≤ variance m l n W V (a+1) := by
  unfold variance
  rw [Nat.succ_mul a, ← Nat.add_assoc]
  exact Nat.add_le_add_left (growth_le n) _

/-- Pay for all projections from the initial basis just once. -/
def stepBits (m l n W V : ℕ) : ℕ :=
  budget m l n (ProjectionBits.poly m l W) (variance m l n W V l)

/-- Bound for the child built from scratch and one final binary forest. -/
def total (m l n W V : ℕ) : ℕ := l * stepBits m l n W V + budget m l n W V

theorem stepBits_mono (hm : m ≤ m') (hl : l ≤ l') (hn : n ≤ n') (hw : W ≤ W')
    (hv : V ≤ V') : stepBits m l n W V ≤ stepBits m' l' n' W' V' := by
  have proj : ProjectionBits.poly m l W ≤ ProjectionBits.poly m' l' W' := by
    rw [ProjectionBits.poly_eq, ProjectionBits.poly_eq]
    gcongr
  apply budget_mono hm hl hn proj
  unfold variance rise depthCap
  simp only [Nat.pow_eq]
  gcongr

theorem stepBits_le (m l n W V : ℕ) :
    stepBits m l n W V ≤ 256 * (m+l+n+W+V+1)^10 := by
  let D := m+l+n+W+V
  calc
    _ ≤ stepBits D D D D D := stepBits_mono (by omega) (by omega) (by omega) (by omega) (by omega)
    _ ≤ 256 * (D+1)^10 := by
      simp only [stepBits, variance, rise, budget, depthCap, Nat.pow_eq,
        increment_eq, ProjectionBits.poly_eq]
      ring_nf
      omega

theorem total_le (m l n W V : ℕ) :
    total m l n W V ≤ 384 * (m+l+n+W+V+1)^11 := by
  let D := m+l+n+W+V+1
  calc
    _ ≤ D * (256 * D^10) + 128 * D^9 :=
      Nat.add_le_add (Nat.mul_le_mul (by omega) (stepBits_le ..)) (budget_le ..)
    _ ≤ 384 * D^11 := by
      have h : D^9 ≤ D^11 := Nat.pow_le_pow_right (by unfold D; omega) (by decide)
      ring_nf
      omega

section Rates

variable {M L N F G D Y : Cost}

/-- Rate of the additive increment before the incoming magnitude is included. -/
theorem increment_rate (hm : HasRate M 0) (hl : HasRate L 0) (hn : HasRate N 0)
    (hf : HasRate F 0) (hg : HasRate G 0) (hd : HasRate D 0) :
    HasRate (fun n b => increment (M n b) (L n b) (N n b) (F n b) (G n b) (D n b)) 0 := by
  have h := LinkRate.succ_rate le_rfl (((((hm.add hl).add hn).add hf).add hg).add hd)
  exact (LinkRate.scale_rate 64 (HeadRate.Poly.power_rate h 7)).mono fun _ _ => increment_le ..

theorem budget_rate (hm : HasRate M 0) (hl : HasRate L 0) (hn : HasRate N 0)
    (hf : HasRate F 0) (hg : HasRate G 0) :
    HasRate (fun n b => budget (M n b) (L n b) (N n b) (F n b) (G n b)) 0 := by
  have h := LinkRate.succ_rate le_rfl ((((hm.add hl).add hn).add hf).add hg)
  exact (LinkRate.scale_rate 128 (HeadRate.Poly.power_rate h 9)).mono fun _ _ => budget_le ..

theorem total_rate (hm : HasRate M 0) (hl : HasRate L 0) (hn : HasRate N 0)
    (hf : HasRate F 0) (hg : HasRate G 0) :
    HasRate (fun n b => total (M n b) (L n b) (N n b) (F n b) (G n b)) 0 := by
  have h := LinkRate.succ_rate le_rfl ((((hm.add hl).add hn).add hf).add hg)
  exact (LinkRate.scale_rate 384 (HeadRate.Poly.power_rate h 11)).mono fun _ _ => total_le ..

theorem signed_rate (hm : HasRate M 0) (hl : HasRate L 0) (hn : HasRate N 0)
    (hf : HasRate F 0) (hg : HasRate G 0) (hy : HasRate Y 0) :
    HasRate (fun n b => Y n b + budget (M n b) (L n b) (N n b) (F n b) (G n b) + 1) 0 :=
  LinkRate.succ_rate le_rfl (hy.add (budget_rate hm hl hn hf hg))

end Rates

#print axioms depthCap
#print axioms budget
#print axioms rise
#print axioms variance
#print axioms stepBits
#print axioms total
#print axioms increment_eq
#print axioms increment_mono
#print axioms log_le
#print axioms depth_le
#print axioms budget_mono
#print axioms growth_le
#print axioms variance_succ
#print axioms stepBits_mono
#print axioms increment_le
#print axioms budget_le
#print axioms stepBits_le
#print axioms total_le
#print axioms increment_rate
#print axioms budget_rate
#print axioms signed_rate
#print axioms total_rate

end CVPRelease.RootDigits
