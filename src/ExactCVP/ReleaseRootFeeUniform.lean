import ExactCVP.ReleaseRootFeeTrace

/-! # Uniform estimates for arbitrary physical words and individual calls -/
namespace CVPRelease.RootFee

open Spec (Coeff cvpBits)
open RootReturn (Data Back)
open LinftySVP.Algorithm (State Program bits)
open CVP.Parameters (Cost Schedule Fits HasRate alpha gamma)
open InputBounds (W)
open FinishRate (rowWidth rowWidth_le)

variable {c : Schedule} {j : Mode} {X Y PC Init : Cost} {ρ δ : ℝ}
    {m n L H B F pc : ℕ} {D : Data m n} {raw : List (Coeff n)}

theorem Input.mono (h : Input j c X L D raw) (le : X n L ≤ Y n L) : Input j c Y L D raw :=
  ⟨h.d,h.a,h.rows,h.wire,h.scale,h.posted.mono le,h.R,h.K,h.signed,h.corrections.trans le⟩

/-- Physical widths may be specified separately. The functions PC and
Init are bit allowances, never numerical address limits. -/
def external (PC Init : Cost) : Cost := fun n L => W L + PC n L + Init n L

theorem external_rate (p : HasRate PC 0) (f : HasRate Init 0) :
    HasRate (external PC Init) 0 := (dataWidth_rate.add p).add f

theorem extend (h : Input j c dataWidth L D raw)
    (p : pc.size ≤ PC n L) (f : F.size ≤ Init n L) :
    Input j c (external PC Init) L D raw ∧
    pc.size ≤ external PC Init n L ∧ F.size ≤ external PC Init n L := by
  unfold external
  exact ⟨h.mono ((Nat.le_add_right ..).trans (Nat.le_add_right ..)),
    p.trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..)),f.trans (Nat.le_add_left ..)⟩

/-- An alternative estimate for arbitrary raw representations. No condition
on the reduced scale, denominator divisibility or correction algorithm is used.
The numerical inputs are the dimensions and the two list counts. -/
structure Binary (j : Mode) (c : Schedule) (X : Cost) (L : ℕ) (D : Data m n)
    (H B F : ℕ) (raw : List (Coeff n)) (pc : ℕ) : Prop where
  d : D.d = depth c n j
  a : D.a = allowance c n j
  rows : m ≤ L
  wire : (cvpBits D.A D.t).length ≤ W L
  ports : Ports D H B F pc (X n L)
  posted : Posted D (X n L)
  R : raw.length ≤ ForestInput.count n 4 * Front.cap D.a D.d (Regime.pad n)
  K : D.us.length ≤ moves L D.d
  signed : ∀ y ∈ raw, ∀ i, bits (y i) ≤ SpineBudget.coefficients n L
  corrections : ∀ y ∈ D.us, ∀ i, bits (y i) ≤ X n L

def enlarged (X : Cost) (n L : ℕ) := L + X n L

theorem enlarged_rate (x : HasRate X 0) : HasRate (enlarged X) 0 :=
  LinkRate.length_rate.add x

theorem Binary.input (h : Binary j c X L D H B F raw pc) :
    Input j c dataWidth (enlarged X n L) D raw := by
  let J := enlarged X n L
  have le : L ≤ J := Nat.le_add_right ..
  have x : X n L ≤ W J := (Nat.le_add_left ..).trans (InputBounds.length_le_W J)
  have post := h.posted.mono x
  have scale : Spine.Fits (W J) ((D.x : ℚ) / D.y) := by
    by_cases y : D.y = 0
    · rw [y,Nat.cast_zero,div_zero]
      exact (show Spine.Fits 1 0 by unfold Spine.Fits; decide).mono (InputBounds.W_pos J)
    have q := InputBounds.fits_ratio (a := (D.x : ℤ)) (Nat.pos_of_ne_zero y)
      (by rw [Int.natAbs_natCast]; exact post.x) post.y
    rw [Int.cast_natCast] at q
    exact q
  have w := InputBounds.W_mono le
  refine ⟨h.d,h.a,h.rows.trans le,h.wire.trans w,scale,post,?_,?_,?_,
    (rowWidth_le.mpr h.corrections).trans x⟩
  · rw [← h.a,← h.d]
    exact h.R
  · rw [← h.d]
    exact h.K.trans (Nat.mul_le_mul_right _ w)
  · apply (rowWidth_le.mpr h.signed).trans
    change _ ≤ SpineBudget.coefficients n J
    simp only [SpineBudget.coefficients,SpineBudget.increment,Nat.pow_eq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right le n) w) w) _) _) _) 7))

theorem Binary.estimate (h : Binary j c X L D H B F raw pc) :
    Estimate j c dataWidth (enlarged X n L) D H B F raw pc :=
  h.input.estimate (h.ports.mono ((Nat.le_add_left ..).trans (InputBounds.length_le_W _)))

/-- A family can choose a different state, memory geometry and list at
each original size. Zero is allowed at sizes omitted from the family. -/
def Measured (j : Mode) (c : Schedule) (X T A : Cost) :=
  ∀ n L, (T n L = 0 ∧ A n L = 0) ∨
    ∃ (m : ℕ) (D : Data m n) (H B F : ℕ) (raw : List (Coeff n)) (pc : ℕ),
      Binary j c X L D H B F raw pc ∧
      T n L = cost j D H B F raw pc ∧ A n L = next j D B F raw - F

theorem measured {T A : Cost} (fit : Fits c ρ δ) (x : HasRate X 0)
    (obs : Measured j c X T A) :
    HasRate T (exponent c j) ∧ HasRate A 1 ∧ HasRate (fun n L => (A n L).size) 0 ∧
    HasRate (fun n L => A n L - dictionaries n) (exponent c j) := by
  have r := rates fit dataWidth_rate j
  have idx := enlarged_rate x
  have le (n L : ℕ) : T n L ≤ price j c dataWidth n (enlarged X n L) ∧
      A n L ≤ room j c n (enlarged X n L) ∧
      A n L - dictionaries n ≤ growth j c n (enlarged X n L) := by
    rcases obs n L with ⟨t,a⟩ | ⟨m,D,H,B,F,raw,pc,h,t,a⟩
    · simp [t,a]
    · rw [t,a]
      exact ⟨h.estimate.time,h.estimate.increase,h.estimate.extra⟩
  have alloc : HasRate A 1 :=
    (SvcRate.reindex_rate r.allocation idx).mono (fun n L => (le n L).2.1)
  exact ⟨(SvcRate.reindex_rate r.time idx).mono (fun n L => (le n L).1),alloc,
    FinishRate.size_rate alloc,(SvcRate.reindex_rate r.additional idx).mono
      (fun n L => (le n L).2.2)⟩

theorem measured_hot {T A : Cost} (fit : Fits c ρ δ) (x : HasRate X 0)
    (obs : ∀ n L, (T n L = 0 ∧ A n L = 0) ∨
      ∃ (m : ℕ) (D : Data m n) (H B F : ℕ) (raw : List (Coeff n)) (pc : ℕ),
        Binary .hot c X L D H B F raw pc ∧ T n L = D.hotCost B F raw H pc ∧
        A n L = (D.site B F raw).free - F) :
    HasRate T (1-gamma c) ∧ HasRate A 1 ∧
    HasRate (fun n L => A n L - dictionaries n) (1-gamma c) := by
  obtain ⟨t,a,_,e⟩ := measured (j := .hot) (T := T) (A := A) fit x obs
  exact ⟨t,a,e⟩

theorem measured_cold {T A : Cost} (fit : Fits c ρ δ) (x : HasRate X 0)
    (obs : ∀ n L, (T n L = 0 ∧ A n L = 0) ∨
      ∃ (m : ℕ) (D : Data m n) (H B F : ℕ) (raw : List (Coeff n)) (pc : ℕ),
        Binary .cold c X L D H B F raw pc ∧ T n L = D.coldCost B F raw H pc ∧
        A n L = DirectPick.finish (D.site B F raw) (D.out raw).length n - F) :
    HasRate T (1-alpha c) ∧ HasRate A 1 ∧
    HasRate (fun n L => A n L - dictionaries n) (1-alpha c) := by
  obtain ⟨t,a,_,e⟩ := measured (j := .cold) (T := T) (A := A) fit x obs
  exact ⟨t,a,e⟩

#print axioms external
#print axioms enlarged
#print axioms Binary.input
#print axioms Binary.estimate
#print axioms measured
#print axioms measured_hot
#print axioms measured_cold

end CVPRelease.RootFee
