import ExactCVP.ReleaseFreshRun
import ExactCVP.ReleaseTreeAppend
import ExactCVP.ReleaseTreeHead
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseForestArgs
import ExactCVP.ReleaseFreshSingle

/-!
# Scalar bounds for the post-head tree

The leaf estimate is supplied at the entry PC. The two instructions before
the producer move that PC, so the producer has a slightly different radius.
All other prices are bounded from the caller's words, with no layout premise.
-/

namespace CVPRelease.TreeTailRate

open LeafBatch (Job)
open TreeAppend (inner)
open RouteKeysRAM.Table (bitCount_eq)

variable {d r D c b : ℕ} {J : Job d r D c} {a : TreeEdge.Args}

/-- A width estimate for an addition with different bounds on the summands. -/
theorem add_bits {x y u v : ℕ} (hx : x.size ≤ u) (hy : y.size ≤ v) :
    (x+y).size ≤ u+v+1 :=
  ScalarBounds.size_add (hx.trans (Nat.le_add_right ..)) (hy.trans (Nat.le_add_left ..))

theorem max_bits {x y u : ℕ} (hx : x.size ≤ u) (hy : y.size ≤ u) :
    (max x y).size ≤ u := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem offset_bits {x y u : ℕ} (hx : x.size ≤ u) (hy : y ≤ 2047) :
    (x+y).size ≤ u+12 :=
  add_bits hx (Nat.size_le.mpr (show y < 2^11 by omega))

theorem count_bits {k cap : ℕ} (hk : k.size ≤ b) (hc : cap.size ≤ b) :
    (k+cap+1).size ≤ b+2 :=
  ScalarBounds.size_add (ScalarBounds.size_add hk hc)
    ((show (1:ℕ).size ≤ 1 by decide).trans (Nat.le_add_left ..))

/-- The row reservation in a single tree, with both dimension and depth bounded by b. -/
def cells (b : ℕ) := 3*Nat.pow b 2 + 10*b + 29

theorem cellRate_le {n j : ℕ} (hn : n ≤ b) (hj : j ≤ b) :
    TreeAppend.cellRate n j ≤ cells b := by
  calc
    _ ≤ TreeAppend.cellRate b b := by
      unfold TreeAppend.cellRate TreeEdge.stride Front.groupBits
      gcongr
    _ = cells b := by
      unfold TreeAppend.cellRate TreeEdge.stride Front.groupBits cells
      rw [Nat.pow_eq]
      ring

theorem stride_le {j : ℕ} (hj : j ≤ b) : TreeEdge.stride j ≤ cells b := by
  have h := cellRate_le (Nat.zero_le b) hj
  unfold TreeAppend.cellRate at h
  omega

/-- Relocating the leaf batch past the save changes only one summand. -/
theorem inner_radius (J : Job d r D c) : (inner J).R ≤ J.R + 1 := by
  have small : (2:ℕ).size ≤ (J.pc+28).size := Nat.size_le_size (by omega)
  have h := ScalarBounds.size_add (le_refl (J.pc+28).size) small
  rw [show J.pc+28+2 = J.pc+2+28 by omega] at h
  simp only [Job.radius_eq, TreeAppend.inner, EndLeaf.baseBits, PickRow.baseBits,
    ScalarBounds.bits_eq_size]
  omega

/-- The independent scalar inputs for the tail. The ordinary leaf radius
already pays for the dimension, arrival count, destination and PC widths. -/
structure TailInputs (J : Job d r D c) (a : TreeEdge.Args) (b : ℕ) : Prop where
  radius : J.R ≤ b
  word : J.W.width ≤ b
  depth : a.j ≤ b
  matrix : a.mat.size ≤ b
  quota : a.B.size ≤ b
  used : a.prior.size ≤ b
  concat : a.acc.size ≤ b
  remaining : a.remaining.size ≤ b

theorem leaf_scalars (h : J.R ≤ b) :
    15*d+r ≤ b ∧ J.k.size ≤ b ∧ J.dst.size ≤ b ∧ J.pc.size ≤ b := by
  have hpc := Nat.size_le_size (Nat.le_add_right J.pc 28)
  simp only [Job.radius_eq, EndLeaf.baseBits, PickRow.baseBits, ScalarBounds.bits_eq_size] at h
  omega

/-- A single address bound for the producer's end, route and peel bases,
and the highest possible scratch address. -/
theorem ceiling_bits (h : TailInputs J a b) :
    (TreeEdge.ceiling J a).size ≤ 2*b + cells b + 3 := by
  obtain ⟨hn,hk,hd,_⟩ := leaf_scalars h.radius
  have hg := (Nat.size_le_size (TreeAppend.growth_le J a)).trans
    (ScalarBounds.size_mul (count_bits hk h.quota)
      ((Setup.size_self _).trans (cellRate_le hn h.depth)))
  rw [TreeAppend.ceiling_eq]
  exact (add_bits hd hg).trans (by omega)

theorem bases_bits (h : TailInputs J a b) :
    J.stop.size ≤ 2*b + cells b + 3 ∧
    (TreeEdge.peelBase J a).size ≤ 2*b + cells b + 3 := by
  have p : TreeEdge.peelBase J a ≤ TreeEdge.ceiling J a := by
    unfold TreeEdge.ceiling
    omega
  have s : J.stop ≤ TreeEdge.peelBase J a := by
    unfold TreeEdge.peelBase TreeEdge.pathBase
    omega
  have hp := (Nat.size_le_size p).trans (ceiling_bits h)
  exact ⟨(Nat.size_le_size s).trans hp,hp⟩

theorem linkWidth_le (h : TailInputs J a b) :
    TreeAppend.linkWidth (inner J) a ≤ 12*b + cells b + 23 := by
  obtain ⟨hn,hk,hd,hpc⟩ := leaf_scalars h.radius
  have dm := (Setup.size_self d).trans (show d ≤ b by omega)
  have rm := (Setup.size_self r).trans (show r ≤ b by omega)
  have first := add_bits (add_bits (add_bits (show (256:ℕ).size ≤ 9 by decide) dm) rm) hk
  have mid := add_bits (add_bits (add_bits first hd) (bases_bits h).1)
    ((Setup.size_self _).trans h.depth)
  have last := add_bits (add_bits (add_bits (add_bits (add_bits mid h.matrix) h.quota)
    h.used) h.concat) h.remaining
  rw [TreeAppend.linkWidth, ScalarBounds.bits_eq_size]
  apply max_bits
  · exact last.trans (by omega)
  · change (J.pc+2+576).size ≤ _
    rw [Nat.add_assoc]
    exact (offset_bits hpc (by decide)).trans (by omega)

/-- The explicit quadratic width polynomial. -/
def R (b : ℕ) := 8*cells b + 64*b + 256

/-- The per-arrival or per-quota factor, independent of all addresses and counts. -/
def poly (b : ℕ) := TreeAppend.factor * Nat.pow (R b) 21

theorem width_le (h : TailInputs J a b) : TreeAppend.width J a ≤ R b := by
  obtain ⟨hn,hk,_,hpc⟩ := leaf_scalars h.radius
  obtain ⟨stop,peel⟩ := bases_bits h
  have leaf := (inner_radius J).trans (Nat.add_le_add_right h.radius 1)
  have link := linkWidth_le h
  have st := stride_le h.depth
  have dep := h.depth
  have group : Front.groupBits a.j + 1 ≤ 2*b + 3 := by unfold Front.groupBits; omega
  have site : ((inner J).pc+664).size ≤ b+12 := by
    change (J.pc+2+664).size ≤ _
    rw [Nat.add_assoc]
    exact offset_bits hpc (by decide)
  have route : TreeAppend.routeWidth (inner J) a ≤ 4*b + 2*cells b + 18 := by
    simp only [TreeAppend.routeWidth, bitCount_eq]
    change J.stop.size + J.k.size + ((inner J).pc+664).size + TreeEdge.stride a.j + 3 ≤ _
    omega
  have hj := (Setup.size_self _).trans h.depth
  have n := (Setup.size_self _).trans hn
  have quota := h.quota
  have peelW : TreeAppend.peelWidth (inner J) a ≤ 7*b + cells b + 30 := by
    simp only [TreeAppend.peelWidth, PeelRAM.addressRate, bitCount_eq]
    change (15*d+r).size + a.j.size + J.k.size + a.B.size +
      (TreeEdge.peelBase J a).size + ((inner J).pc+664).size + 15 ≤ _
    omega
  have ceil := ceiling_bits h
  have copy : TreeAppend.copyWidth J a ≤ 2*b + cells b + 12 := by
    rw [TreeAppend.copyWidth, bitCount_eq]
    exact max_bits (ceil.trans (by omega)) ((offset_bits hpc (by decide)).trans (by omega))
  have pub : TreeAppend.publishWidth J a ≤ 7*b + cells b + 3 := by
    simp only [TreeAppend.publishWidth, bitCount_eq]
    have := Setup.size_self d
    have := Setup.size_self r
    omega
  have := h.word
  have := h.used
  have := h.remaining
  simp only [TreeAppend.width, bitCount_eq, R]
  omega

theorem rate_le (h : TailInputs J a b) : TreeAppend.rate J a ≤ poly b :=
  (TreeAppend.polynomial J a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (width_le h) 21))

theorem budget_le (h : TailInputs J a b) :
    TreeAppend.budget J a ≤ (J.k+a.B+1)*poly b :=
  Nat.mul_le_mul_left _ (rate_le h)

#print axioms cells
#print axioms R
#print axioms poly
#print axioms inner_radius
#print axioms ceiling_bits
#print axioms width_le
#print axioms budget_le

end CVPRelease.TreeTailRate
