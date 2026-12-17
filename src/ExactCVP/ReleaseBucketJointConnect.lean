import ExactCVP.ReleaseBucketJointMeter

/-! # Joint tape law and continuation of the dense search -/

namespace CVPRelease.BucketJoint

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open BucketDraw (Sample k len ep xp l r h j out)
open FlexBucket (request selected emitted pairedIDs stable overflow)
open Pilot


open CVP.Parameters (Schedule)
open Spec (Basis)

variable {m n p Q b : ℕ} {xs : List (Coeff n)} {s : State} {P : Program}
    {μ : PMF (Flow.Exit (Sample xs.length n))}

/-- The width in DenseCoeff.runWith and the one calculated by the RAM
are equal, including for a singleton input. -/
theorem tape_width (u n : ℕ) :
    k u = u.log2 ∧ len u n = u.log2 * n + u.log2 := by
  rw [Nat.log2_eq_log_two]
  exact ⟨rfl,rfl⟩

/-- Every structured entry is still present at the corresponding tape
position. The offset starts at k*n, with no gap or field transposition. -/
theorem Returned.slots {t : State} {i : ℕ} {φ : Sample xs.length n}
    (d : Returned s b p Q xs φ t i) :
    (∀ r : Fin (k xs.length), ∀ j : Fin n,
      t.mem (p + (j.val + n*r.val)) = B.tag (Truncate.asBool (φ.1 r j))) ∧
    ∀ r : Fin (k xs.length),
      t.mem (p + (k xs.length*n + r.val)) = B.tag (Truncate.asBool (φ.2 r)) := by
  have slot (x : (Fin (k xs.length) × Fin n) ⊕ Fin (k xs.length)) := by
    have eq := d.tape (Truncate.slotEquiv (k xs.length) n x)
    unfold BucketDraw.encode at eq
    rw [Truncate.writeDraw_bit] at eq
    exact eq
  exact ⟨fun r j => slot (.inl (r,j)), fun r => slot (.inr r)⟩

/-- The original fair tape jointly with the pilot header and positions,
all observed after the variable-duration worker. -/
theorem Joint.tape_law (d : Joint P s b p Q xs μ) :
    μ.map (fun x => (Draw.observe p (len xs.length n) x.state,
      R.Check.readWords x.state.mem, overflow x.state.mem)) =
    (Truncate.uniform (Fin (len xs.length n) → Bool)).map fun bits =>
      let a := Truncate.readDraw (k := k xs.length) (n := n) bits
      (bits, (reference p Q xs a).words, (reference p Q xs a).overflow) := by
  obtain ⟨_,finish,_,r,rfl⟩ := d.exactPath
  rw [exits, PMF.map_comp, ← Truncate.readDraw_uniform, PMF.map_comp]
  apply congrArg (PMF.map · (Truncate.uniform (Fin (len xs.length n) → Bool)))
  funext bits
  let a := Truncate.readDraw (k := k xs.length) (n := n) bits
  have same : Draw.observe p (len xs.length n) (finish a) = BucketDraw.encode a :=
    B.drawRead_tagged (B.drawTagged_ofFn.mpr (r.paid a).tape)
  change (Draw.observe p (len xs.length n) (finish a),R.Check.readWords (finish a).mem,
    overflow (finish a).mem) = (bits,(reference p Q xs a).words,(reference p Q xs a).overflow)
  rw [same, show BucketDraw.encode a = bits from BucketDraw.encode_decode bits,
    (r.paid a).output.result.words,(r.paid a).output.result.exceeded]
  rfl

/-- Exact agreement for every probabilistic signed-experiment interpreter.
The abstract continuation consumes the original rows and actual output
words, without a second draw or another bucket join. -/
theorem Joint.runWith {c : Schedule} (d : Joint P s b p (Meter.limit c n) xs μ)
    (A : Basis m n) (t t₁ t₂ : Fin m → ℚ) (h : Coeff n) (ys : List (Coeff n))
    (draw : DenseCoeff.Interpreter n PMF) :
    DenseCoeff.runWith c A t t₁ t₂ h xs ys
      (fun r => Truncate.uniform (Fin r → Bool)) draw =
      μ.bind (fun x => denseTail c A t t₁ t₂ h xs ys draw x.state.mem) := by
  have eq : DenseCoeff.runWith c A t t₁ t₂ h xs ys
      (fun r => Truncate.uniform (Fin r → Bool)) draw =
      (Truncate.uniform (Sample xs.length n)).bind
        (DenseCoeff.onDrawWith c A t t₁ t₂ h xs ys draw) := by
    unfold DenseCoeff.runWith
    rw [Nat.log2_eq_log_two, ← Truncate.readDraw_uniform, PMF.bind_map]
    rfl
  rw [eq, ← d.uniform, PMF.bind_map]
  apply Flow.bind_on
  intro x hx
  exact (d.supported x hx).continue_dense A t t₁ t₂ h ys draw

#print axioms Returned.slots
#print axioms Joint.tape_law
#print axioms Joint.runWith

end CVPRelease.BucketJoint
