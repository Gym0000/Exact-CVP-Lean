import ExactCVP.ReleaseIssuedClipExit

/-! # The additional fee and its dependence on relocation and on the wire -/

namespace CVPRelease.IssuedClip

open LinftySVP.Algorithm (bits Program State)
open Spec (Basis svpBits)
open QueryRAM (inputBits tableBits)
open MatVec (Mat)
open NetTape (Call)
open ShortBits (cap)
open Issued (frontier)
open CVPRelease.Flow (Exit)
open Simulation (Mark)

variable {m n p b q r z o height l w f u T : ℕ} {A : Basis m n} {c : Call m n}
  {tape : NetTape.Tape n height} {e : ℤ} {X : Mat m n} {H S : Program}
  {s : State} {μ : PMF (Exit Mark)} {ν : PMF (Exit (Spec.Coeff n))} {τ : CVP.Parameters.Cost}

theorem budget_eq (w m n u : ℕ) :
    budget w m n u =
      10*n*n + 72*n + 90 + 24*w + 12*n.size + m*(10*n+23) + 5*u := by
  rw [budget,ClipRAM.finish_rate,ClipRAM.budget]
  omega

theorem product_size (i j : ℕ) : (i*j).size ≤ i.size+j.size := by
  have h := LinftySVP.Algorithm.bits_mul_bound (i : ℤ) (j : ℤ)
  rw [← Nat.cast_mul] at h
  exact h

/-- Both relocation parameters, the service image size and the numerical
frontier contribute only their binary lengths to the extra per-tick charge. -/
theorem address_bound (p l pc sz : ℕ) :
    (max (frontier p l) (endPC pc sz)).size ≤ p.size + 5*l.size + pc.size + sz.size + 16 := by
  apply ClipRAM.max_width
  · have eq : frontier p l = p + (2+l+cap l+cap l) := by
      unfold Issued.frontier Issued.dst Issued.out
      omega
    have cs : (cap l).size ≤ l.size+l.size := product_size l l
    have := ClipRAM.sum_width 2 l
    have := ClipRAM.sum_width (2+l) (cap l)
    have := ClipRAM.sum_width (2+l+cap l) (cap l)
    have := ClipRAM.sum_width p (2+l+cap l+cap l)
    have : (2 : ℕ).size = 2 := by decide
    rw [eq]
    omega
  · have := product_size 16 sz
    have := ClipRAM.sum_width 444 (16*sz)
    have := ClipRAM.sum_width pc (444+16*sz)
    have : (16 : ℕ).size = 5 := by decide
    have : (444 : ℕ).size = 9 := by decide
    unfold endPC
    omega

def feeBound (a w m n u : ℕ) :=
  (1 + 3*a + (12*w + 6*n.size + m.size + 2*u + a + 6)^2) * budget w m n u

theorem fee_bound (p l pc sz w m n u : ℕ) :
    fee p l (endPC pc sz) w m n u ≤
      feeBound (p.size + 5*l.size + pc.size + sz.size + 16) w m n u := by
  have wa := address_bound p l pc sz
  have wd := ClipRAM.width_bound (MatVec.outWidth w n) m n u
  rw [fee_eq]
  unfold feeBound ClipRAM.tickPrice ClipRAM.wordBound
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add (by omega)
  apply Nat.pow_le_pow_left
  unfold MatVec.outWidth at wd ⊢
  omega

/-- The service is charged exactly once with its own execution clock. -/
theorem additive (p pc sz m n w f l u T : ℕ) :
    price p pc sz m n w f l u T =
      Issued.price p pc sz m n w f l T +
      ClipRAM.tickPrice (frontier p l) (endPC pc sz) (MatVec.outWidth (width w f l) n) m n u *
        (13 + ClipRAM.finishBudget (width w f l) m n u) := by
  rw [price,fee_eq]

theorem fee_mono {l' w' L : ℕ} (hl : l ≤ l') (hw : w ≤ w') :
    fee p l L w m n u ≤ fee p l' L w' m n u := by
  have ha := Nat.size_le_size (max_le_max_left L (Issued.frontier_mono (p := p) hl))
  rw [max_comm L, max_comm L] at ha
  have wd : ClipRAM.width (MatVec.outWidth w n) m n u ≤
      ClipRAM.width (MatVec.outWidth w' n) m n u := by
    unfold ClipRAM.width MatVec.outWidth ScoreRAM.scoreWidth ScoreRAM.dotWidth
    omega
  rw [fee_eq,fee_eq]
  unfold ClipRAM.tickPrice ClipRAM.wordBound
  apply Nat.mul_le_mul
  · apply Nat.add_le_add (by omega)
    apply Nat.pow_le_pow_left
    omega
  · rw [ClipRAM.finish_rate,ClipRAM.finish_rate]
    omega

/-- A common bound for all issued tapes of a height, including failures.
The upstream allowance maximizes over shorter guest clocks. -/
noncomputable def allowance (S : Program) (τ : CVP.Parameters.Cost) (A : Basis m n)
    (X : Mat m n) (e : ℤ) (height p pc u : ℕ) :=
  let l := SvcRate.queryWidth ((svpBits A).length + height)
  let w := width (bits e + tableBits X + height + 17) (height + 1) l
  Issued.allowance S τ A X e height p pc + fee p l (endPC pc S.length) w m n u

theorem uniform (h : Issued.Answered H S s b q r p e X A height c τ μ)
    (ask : NetTape.prepare A height tape = .ask c) :
    cost p s.pc S.length u (τ n (length c)) e X c ≤ allowance S τ A X e height p s.pc u := by
  have hl : length c ≤ SvcRate.queryWidth ((svpBits A).length + height) := h.length
  obtain ⟨hw,hf⟩ := Issued.ask_width (X := X) (e := e) ask
  exact Nat.add_le_add (h.bound ask) (fee_mono hl
    (max_le_max hf (max_le_max hw (ShortBits.cap_mono hl))))

/-- Separate the polynomial host charges from the exact external service. -/
theorem Run.polynomial (h : Run H S s b q r p z o u e X A c T μ ν) :
    let l := length c
    let w := inputBits e X c.change
    let f := bits c.multiplier
    cost p s.pc S.length u T e X c ≤
      Issued.hostPoly p.size s.pc.size m n w f +
      Decode.price (frontier p l) p (s.pc+137) S.length l T +
      feeBound (p.size + 5*l.size + s.pc.size + S.length.size + 16) (width w f l) m n u :=
  Nat.add_le_add h.issued.polynomial (fee_bound ..)

end CVPRelease.IssuedClip
