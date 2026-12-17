import ExactCVP.ReleaseListRise
import ExactCVP.ReleaseAuxScalar
import ExactCVP.ReleaseRisePrice
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseLayerPrice
import ExactCVP.ReleaseRootDigits
import ExactCVP.ReleaseHeadRate
import ExactCVP.ReleaseLinkRate

/-!
# From the original list call to the reverse reader

The bound on the descriptor pays for the two raw seed words. The Gram cache
is computed from the actual rational wire. Its address and the packed base
are both below the original frontier, independently of the space between them.
-/

namespace CVPRelease.AuxFields

open LinftySVP.Algorithm (Program State bits)
open RootReturn (Data)
open ListSpine (variance seed desc Descent)
open CVP.Parameters (Cost HasRate)
open LinkRate (rank_rate scale_rate const_rate)

variable {m n H g a L b : ℕ} {D : Data m n} {P : Program} {s v : State}
  {back : List (Spine.Frame n)}

/-- Width at the reverse entry, allowing six addresses per possible record. -/
def sourceBits (n L b : ℕ) :=
  b + LayerPrice.expanded (InputBounds.W L) + 6*(n+1) + 16

theorem sourceBits_rate {B : Cost} (hb : HasRate B 0) :
    HasRate (fun n L => sourceBits n L (B n L)) 0 :=
  ((hb.add (LayerPrice.expanded_rate InputBounds.W_rate)).add
    (scale_rate 6 (rank_rate.add (const_rate 1)))).add (const_rate 16)

theorem le_sourceBits (n L b : ℕ) : b ≤ sourceBits n L b := by
  unfold sourceBits
  omega

/-- The seed in the first physical record need not be a reduced fraction. -/
theorem seed_bits (hd : D.width ≤ b) :
    bits (seed D).num ≤ b ∧ bits (seed D).den ≤ b := by
  have x : (D.x : ℤ) ∈ D.words := by simp [RootReturn.Data.words]
  have y : (D.y : ℤ) ∈ D.words := by simp [RootReturn.Data.words]
  exact ⟨(D.word_fit x).trans hd, (D.word_fit y).trans hd⟩

theorem first_free (D : Data m n) (g a : ℕ) (hh : H.size ≤ b) :
    (desc D H g a).firstFree.size ≤ sourceBits n L b := by
  let x := desc D H g a
  have len := x.length.2
  have left := TrimRAM.size_sum H 14
  have right := Setup.size_self (6*x.frames.length)
  have lit : Nat.size 14 = 4 := by decide
  change (H + 14 + 6*x.frames.length).size ≤ _
  refine (TrimRAM.size_sum _ _).trans ?_
  unfold sourceBits
  omega

/-- Recover the numerator, divisor, diagonal and predecessor widths used by
the actual descent. No bound on a computed cache is needed at the interface. -/
theorem input_bits (h : Descent D H g a P s v)
    (wire : (Spec.cvpBits D.A D.t).length ≤ InputBounds.W L) (hd : D.width ≤ b) :
    WindowStep.inputBits (LevelReuse.prepare D.A D.t) (seed D) ≤ sourceBits n L b := by
  have small : ChartPack.Small (LevelReuse.prepare D.A D.t)
      (LayerPrice.expanded (InputBounds.W L)) :=
    (LayerPrice.original h.request.full D.t wire).small
  have cache := AdjCheck.cacheBits_le.mpr
    (show AdjCheck.Fits _ (LevelReuse.prepare D.A D.t) from
      ⟨fun i => small.entry i i, small.before⟩)
  have big : LayerPrice.expanded (InputBounds.W L) ≤ sourceBits n L b := by
    unfold sourceBits
    omega
  obtain ⟨num, den⟩ := seed_bits hd
  exact max_le (cache.trans big) (max_le (small.scale.trans big)
    (max_le num den |>.trans (le_sourceBits ..)))

/-- Instantiate the price hypotheses at the returned state of the descent.
The split test is the one in the original certificate. -/
theorem conditions (h : Descent D H g a P s v)
    (original : SpineBudget.Original D.A D.t (variance D) ((D.b : ℚ) / D.q) D.d D.a L back)
    (hd : D.width ≤ b) (hh : H.size ≤ b) (pc : v.pc.size ≤ b) :
    RisePrice.Conditions (desc D H g a) v D.d (sourceBits n L b) := by
  have wire := original.input.target.length
  have data := LayerPrice.DataFits.of_wire h.request.full D.t wire
  have upper : InputBounds.W L ≤ sourceBits n L b := by
    apply (LayerPrice.le_expanded _).trans
    unfold sourceBits
    omega
  have before := hh.trans (le_sourceBits n L b)
  have packed : g ≤ H := (Nat.le_add_right ..).trans h.request.lay.stop
  have cache : a ≤ H := (Nat.le_add_right ..).trans h.request.extent
  exact ⟨h.original.start, RisePrice.cacheFor_of_prepare h.request.full rfl,
    ⟨data.ambient.trans upper, data.rank.trans upper, (Nat.size_le_size packed).trans before,
     data.denominator.trans upper, (Nat.size_le_size cache).trans before,
     first_free D g a hh, input_bits h wire hd⟩,
    pc.trans (le_sourceBits ..), original.allowed⟩

/-- Transfer a certificate in any certified backward order to the list used
by the controller, which indexes the same records chronologically. -/
theorem transport (h : Descent D H g a P s v)
    (original : SpineBudget.Original D.A D.t (variance D) ((D.b : ℚ) / D.q) D.d D.a L back) :
    SpineBudget.Original D.A D.t (variance D) ((D.b : ℚ) / D.q) D.d D.a L
      (desc D H g a).frames.reverse :=
  original.transport (SpineLaw.agreement D.A D.t h.request.positiveWidth _)

/-- The two views of frame membership agree even if the first cut is zero. -/
theorem frame_bounds (D : Data m n) (H g a : ℕ)
    (original : SpineBudget.Original D.A D.t (variance D) ((D.b : ℚ) / D.q) D.d D.a L back)
    {i : ℕ} (hi : i < (desc D H g a).frames.length) :
    InputBounds.FrameBounds D.A D.t L (desc D H g a).frames[i] := by
  apply original.input.plan.frames
  rw [show Projector.squares D.A = CVPBase.gsLengthSq D.A from
    funext (Projector.squares_eq D.A)]
  exact List.getElem_mem hi

#print axioms sourceBits
#print axioms sourceBits_rate
#print axioms seed_bits
#print axioms first_free
#print axioms input_bits
#print axioms conditions
#print axioms transport
#print axioms frame_bounds

end CVPRelease.AuxFields
