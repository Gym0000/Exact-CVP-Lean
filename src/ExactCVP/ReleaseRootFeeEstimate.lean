import ExactCVP.ReleaseRootFeeSchedule

/-! # From incoming widths and the two list sizes to the actual prices -/
namespace CVPRelease.RootFee

open CVP.Parameters (Schedule Cost)
open Spec (Coeff cvpBits)
open RootReturn (Data)
open FinishRate (rowWidth rowWidth_le size_self capLimit)
open LinftySVP.Algorithm (bits)
open InputBounds (W)

variable {m n H B F pc L i k : ℕ} {D : Data m n} {raw : List (Coeff n)}
    {c : Schedule} {j : Mode} {X : Cost}

theorem Ports.mono (p : Ports D H B F pc i) (le : i ≤ k) : Ports D H B F pc k :=
  ⟨p.descriptor.trans le,p.roots.trans le,p.free.trans le,p.entry.trans le,
    p.source.trans le,p.matrix.trans le,p.target.trans le,p.moves.trans le⟩

/-- The four actual machine words may contain common factors. -/
structure Posted (D : Data m n) (w : ℕ) : Prop where
  x : D.x.size ≤ w
  y : D.y.size ≤ w
  b : D.b.natAbs.size ≤ w
  q : D.q.natAbs.size ≤ w

theorem Posted.mono (p : Posted D i) (le : i ≤ k) : Posted D k :=
  ⟨p.x.trans le,p.y.trans le,p.b.trans le,p.q.trans le⟩

/-- The input facts used in the estimate. The margin can be arbitrary.
Only the rational value of the variance enters the cap bound. -/
structure Input (j : Mode) (c : Schedule) (X : Cost) (L : ℕ)
    (D : Data m n) (raw : List (Coeff n)) : Prop where
  d : D.d = depth c n j
  a : D.a = allowance c n j
  rows : m ≤ L
  wire : (cvpBits D.A D.t).length ≤ W L
  scale : Spine.Fits (W L) ((D.x:ℚ)/D.y)
  posted : Posted D (X n L)
  R : raw.length ≤ roots n (allowance c n j) (depth c n j)
  K : D.us.length ≤ moves L (depth c n j)
  signed : rowWidth raw ≤ SpineBudget.coefficients n L
  corrections : rowWidth D.us ≤ X n L

def cost (j : Mode) (D : Data m n) (H B F : ℕ) (raw : List (Coeff n)) (pc : ℕ) :=
  match j with
  | .cold => D.coldCost B F raw H pc
  | .hot => D.hotCost B F raw H pc

noncomputable def next (j : Mode) (D : Data m n) (B F : ℕ) (raw : List (Coeff n)) :=
  match j with
  | .cold => DirectPick.finish (D.site B F raw) (D.out raw).length n
  | .hot => (D.site B F raw).free

/-- A payment for one concrete call. All differences are from the
incoming forest cursor, including on a rejected or empty path. -/
structure Estimate (j : Mode) (c : Schedule) (X : Cost) (L : ℕ)
    (D : Data m n) (H B F : ℕ) (raw : List (Coeff n)) (pc : ℕ) : Prop where
  time : cost j D H B F raw pc ≤ price j c X n L
  forward : F ≤ next j D B F raw
  sparse : dictionaries n ≤ next j D B F raw - F
  increase : next j D B F raw - F ≤ room j c n L
  extra : next j D B F raw - F - dictionaries n ≤ growth j c n L
  cursor : (next j D B F raw).size ≤ pointer j c X n L
  picker : D.digits B F raw ≤ 2*width j c X n L + 1
  all : ∀ y ∈ D.out raw, ∀ l, bits (y l) ≤ digits X n L
  winner : ∀ l, bits (D.answer raw l) ≤ digits X n L

theorem legal (c : Schedule) (n : ℕ) (j : Mode) :
    depth c n j ≤ n ∧ allowance c n j ≤ n := by
  cases j
  · exact ⟨(Nat.div_le_self ..).trans (InputBounds.labels_le c n),Nat.sub_le ..⟩
  · exact ⟨Nat.div_le_self ..,by change (59*n+99)/100 ≤ n; omega⟩

namespace Input

variable (h : Input j c X L D raw)
include h

theorem cap (B F pc : ℕ) : (call D B F raw pc).cap ≤ capLimit n L := by
  have matrix : ∀ i k, Spine.Fits (W L) (D.A i k) :=
    fun i k => (InputBounds.fits_of_size ((Wire.cvpBits_bounds D.A D.t).matrix i k)).mono h.wire
  have hd := (size_self D.d).trans (h.d.trans_le (legal c n j).1)
  have hm := h.rows
  apply (CorrectLength.cap_le D.A matrix h.scale D.d).trans
  unfold CorrectLength.fuel capLimit
  gcongr

theorem weight (B F pc : ℕ) :
    (call D B F raw pc).weight ≤ volume n L (allowance c n j) (depth c n j) :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_succ h.R) (Nat.succ_le_succ h.K))
    (Nat.succ_le_succ (h.cap B F pc))

theorem widths (p : Ports D H B F pc (X n L)) :
    Widths D H B F raw pc (width j c X n L) := by
  let w := width j c X n L
  have spread : L ≤ w ∧ n ≤ w ∧ W L ≤ w ∧ SpineBudget.coefficients n L ≤ w ∧
      X n L ≤ w ∧ (volume n L (allowance c n j) (depth c n j)).size ≤ w := by
    unfold w width
    rw [Moves.bits_eq]
    omega
  obtain ⟨length,rank,wire,coeff,ext,vol⟩ := spread
  have words := h.posted.mono ext
  have ⟨r,k,t⟩ := (call D B F raw pc).tail.counters
  have mass := h.weight B F pc
  have size {i : ℕ} (hi : i+1 ≤ (call D B F raw pc).weight) : i.size ≤ w :=
    (Nat.size_le_size (Nat.le_of_succ_le (hi.trans mass))).trans vol
  exact ⟨p.mono ext,h.rows.trans length,rank,h.wire.trans wire,h.signed.trans coeff,
    h.corrections.trans ext,size r,size k,
    (size_self _).trans (h.a.trans_le ((legal c n j).2.trans rank)),
    (size_self _).trans (h.d.trans_le ((legal c n j).1.trans rank)),
    words.x,words.y,words.b,words.q,size t⟩

theorem signed_output :
    (∀ y ∈ D.out raw, ∀ l, bits (y l) ≤ digits X n L) ∧
    (∀ l, bits (D.answer raw l) ≤ digits X n L) := by
  obtain ⟨rows,win⟩ := output_digits D 0 0 raw 0
  have le : max (rowWidth raw) (rowWidth D.us) + (call D 0 0 raw 0).cap.size + 1 ≤
      digits X n L := by
    rw [digits,Moves.bits_eq]
    exact Nat.add_le_add_right (Nat.add_le_add (max_le_max h.signed h.corrections)
      (Nat.size_le_size (h.cap 0 0 0))) _
  exact ⟨fun y hy l => (rows y hy l).trans le,fun l => (win l).trans le⟩

theorem space (B F : ℕ) :
    F ≤ next j D B F raw ∧ dictionaries n ≤ next j D B F raw - F ∧
    next j D B F raw - F ≤ room j c n L := by
  obtain ⟨lo,mid,sparse,diff,hi⟩ := increments D B F raw
  have upper := hi.trans (Nat.add_le_add_left (extra_mono (n := n) h.rows h.R h.K) (dictionaries n))
  cases j
  · exact ⟨lo.trans mid,sparse.trans diff,upper⟩
  · exact ⟨lo,sparse,diff.trans upper⟩

theorem estimate (p : Ports D H B F pc (X n L)) : Estimate j c X L D H B F raw pc := by
  have w := h.widths p
  obtain ⟨lo,sparse,hi⟩ := h.space B F
  obtain ⟨rows,win⟩ := h.signed_output
  refine ⟨?_,lo,sparse,hi,Nat.sub_le_iff_le_add'.mpr hi,endBits_le p.free hi,
    w.digits,rows,win⟩
  cases j
  · exact w.cold (h.weight ..) h.R
  · exact w.hot (h.weight ..)

end Input

#print axioms Input.cap
#print axioms Input.widths
#print axioms Input.signed_output
#print axioms Input.estimate

end CVPRelease.RootFee
