import ExactCVP.ReleaseCorrPassHistory

/-! # Eliminating intermediate widths and computed addresses from the price -/

namespace CVPRelease.CorrPass

open LinftySVP.Algorithm (bits)
open Spec (Basis Coeff)
open Correction (count)
open CorrInit (Config)

variable {m n N e g b : ℕ} {p : Config} {B : Basis m n}
  {t : Fin m → ℚ} {us R : List (Coeff n)}

/-- Only incoming sizes. The end of the move header already dominates
the candidate block, base, both buffer pointers and the move count. -/
def pointerBits (p : Config) (m n N e : ℕ) :=
  p.matrixBase.size + p.targetBase.size + p.moveBase.size + m.size + n.size +
    N.size + p.cap.size + e.size + 8

private theorem max_size (a b : ℕ) : (max a b).size = max a.size b.size := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Nat.size_le_size h)]
  · rw [max_eq_left h, max_eq_left (Nat.size_le_size h)]

private theorem sum_size (a b : ℕ) : (a+b).size ≤ max a.size b.size + 1 := by
  have ha : a < 2 ^ max a.size b.size := Nat.size_le.mp (le_max_left ..)
  have hb : b < 2 ^ max a.size b.size := Nat.size_le.mp (le_max_right ..)
  rw [Nat.size_le, pow_succ]
  omega

private theorem product_size (a b : ℕ) : (a*b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp le_rfl) (Nat.size_le.mp le_rfl)

private theorem pc_size (e : ℕ) {j : ℕ} (hj : j ≤ 255) : (e+j).size ≤ e.size+8 := by
  have : e < 2^e.size := Nat.size_le.mp le_rfl
  rw [Nat.size_le, pow_add]
  omega

theorem displacement_size (cap : ℕ) : (2*cap+1).size ≤ cap.size + 1 := by
  have : cap < 2^cap.size := Nat.size_le.mp le_rfl
  rw [Nat.size_le, pow_succ]
  omega

theorem prep_width (p : Config) (m n N e : ℕ) :
    (max (p.window m).hi (e+61)).size ≤ pointerBits p m n N e := by
  simp only [Config.window, max_size, pointerBits]
  have := pc_size e (j := 61) (by decide)
  omega

theorem array_width (h : CorrInit.Space p m n N) (rows e : ℕ) :
    let A := pointerBits p m n rows e
    let l := p.layout N n
    let cp := p.cp N n
    let up := p.up n
    let cells := Correction.extent m n N l cp up
    (max cells (e+234)).size ≤ A ∧ Correction.addressLength (e+81) m n N l cp up ≤ A := by
  intro A l cp up cells
  have lay := h.bounds
  have H : cp+n ≤ p.moveBase ∧ up ≤ p.moveBase ∧ N*n ≤ cp :=
    ⟨lay.2.2.1.trans ((Nat.le_add_right ..).trans lay.2.2.2.le),
      (Nat.le_add_right ..).trans lay.2.2.2.le, Nat.le_add_left ..⟩
  have sum : (p.moveBase+p.moveBase).size ≤ p.moveBase.size+1 := by
    simpa only [max_self] using sum_size p.moveBase p.moveBase
  have L : (cp+N*n).size ≤ A := (Nat.size_le_size
    (by omega : cp+N*n ≤ p.moveBase+p.moveBase)).trans (sum.trans (by unfold A pointerBits; omega))
  have U : (up+N*n).size ≤ A := (Nat.size_le_size
    (by omega : up+N*n ≤ p.moveBase+p.moveBase)).trans (sum.trans (by unfold A pointerBits; omega))
  have D : cells.size ≤ A := by
    change (max (max (cp+n) (up+N*n))
      (max (p.matrixBase + m*n + n) (p.targetBase+m))).size ≤ _
    have := Nat.size_le_size H.1
    have := sum_size (p.matrixBase+m*n) n
    have := sum_size p.matrixBase (m*n)
    have := product_size m n
    have := sum_size p.targetBase m
    simp only [max_size]
    unfold A pointerBits at *
    omega
  have pos := pc_size e (j := 234) (by decide)
  have lim : (e+81+132).size ≤ (e+234).size := Nat.size_le_size (by omega)
  change _ ∧ (max (max (e+81+132) cells) (max n (cp+N*n))).size ≤ A
  simp only [max_size]
  unfold A pointerBits at *
  omega

/-- User-supplied payload widths can be used uniformly across batches. -/
theorem bounds_of_widths (layout : CorrInit.Space p m n (count us)) (e : ℕ)
    (words : Correction.Words B t g) (coords : CorrBatch.inputWidth R us ≤ b) :
    Bounds (params p B t us R e) g b (pointerBits p m n R.length e) := by
  have arrays := array_width layout R.length e
  exact ⟨words, (CorrBatch.inputWidth_le.mp coords).2,
    (displacement_size p.cap).trans (by unfold pointerBits; omega),
    arrays.2, arrays.1, by change R.length.size ≤ _; unfold pointerBits; omega, coords⟩

theorem input_bounds (layout : CorrInit.Space p m n (count us)) (e : ℕ) :
    Bounds (params p B t us R e) (Spec.cvpBits B t).length (CorrBatch.inputWidth R us)
      (pointerBits p m n R.length e) :=
  bounds_of_widths layout e (Correction.wire_words ..) le_rfl

#print axioms array_width
#print axioms input_bounds

end CVPRelease.CorrPass
