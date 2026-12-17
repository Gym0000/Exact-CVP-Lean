import ExactCVP.ReleaseIntegerTableTV

/-!
# One flat tape for the categorical and adaptive reverse draws

The split is fixed by the materialized table, dimension, input width and
precision. The centers may observe the decoded suffix and all previously
sampled coordinates. Both intervals are reserved even on exhaustion.
-/

namespace CVPRelease.IntegerTable

open GDD.Prob GDD.Sampling
open Scalar (Tape)
open ScalarBounds (ratBits tapeBound)
open IntegerReverse (State)
open Suffix (Table actual)

variable {N d a w p : ℕ} {X Y : Type}

/-- Number of fair bits reserved for the entire reference draw. -/
def bits (t : Table N) (d w p : ℕ) :=
  Suffix.tapeBits t (p+2) + IntegerReverse.tapeBits d w p

theorem bits_bound (v : Fin N → ℚ) (hN : 0 < N) (Q : ℚ) (hQ : 0 < Q)
    (ha : N ≤ 2^a) (d w p : ℕ) :
    bits (build v hN Q (a+p+3)) d w p ≤ (p+2)*(2*a+p+3) + d*tapeBound w p :=
  Nat.add_le_add_right (build_resources v hN Q hQ ha p).whole_tape.2 _

section Reader

variable (t : Table N) (fallback : Fin N) (f : Fin N → X)
    (w p : ℕ) (width : Fin d → ℚ) (centers : X → Fin d → State d → ℚ)
    (assemble : X × State d → Y)

/-- The categorical reader can retain an exhaustion flag as part of its output. -/
def onTape (read : Suffix.Tape t (p+2) → X) (x : Tape (bits t d w p)) : Y :=
  let first := Suffix.tapeBits t (p+2)
  let last := IntegerReverse.tapeBits d w p
  let y := read (Scalar.front first last x)
  let z := IntegerReverse.program w p width (centers y) (Scalar.back first last x)
  assemble (y, z)

/-- Draw from a reusable table, then run the adaptive integer reverse sampler. -/
def program : Tape (bits t d w p) → Y :=
  onTape t w p width centers assemble (Suffix.draw t fallback f)

/-- The flag describes only the categorical scan, even if a later scalar
draw also exhausts its own budget. -/
def programStatus : Tape (bits t d w p) → Bool × Y :=
  onTape t w p width (fun y : Bool × X => centers y.2)
    (fun yz => (yz.1.1, assemble (yz.1.2, yz.2))) (drawStatus t fallback f)

theorem programStatus_eq (x : Tape (bits t d w p)) :
    programStatus t fallback f w p width centers assemble x =
      ((Suffix.attempt t (r := p+2) (Scalar.front _ (IntegerReverse.tapeBits d w p) x)).isNone,
        program t fallback f w p width centers assemble x) := by
  let n := Suffix.tapeBits t (p+2)
  let k := IntegerReverse.tapeBits d w p
  exact congrArg (fun y : Bool × X => (y.1, assemble (y.2,
    IntegerReverse.program w p width (centers y.2) (Scalar.back n k x))))
      (drawStatus_eq t fallback f (r := p+2) (Scalar.front n k x))

/-- Verify the two slices separately. The second slice must be read at
the centers selected by the first, also when the first slice exhausted. -/
theorem programStatus_of_split (x : Tape (bits t d w p)) (y : Bool × X) (z : State d)
    (hfirst : drawStatus t fallback f (r := p+2)
      (Scalar.front (Suffix.tapeBits t (p+2)) (IntegerReverse.tapeBits d w p) x) = y)
    (hlast : IntegerReverse.program w p width (centers y.2)
      (Scalar.back (Suffix.tapeBits t (p+2)) (IntegerReverse.tapeBits d w p) x) = z) :
    programStatus t fallback f w p width centers assemble x = (y.1, assemble (y.2, z)) := by
  subst y z
  rfl

/-- Conditional second-stage law on the full reserved interval. -/
noncomputable def reverseDraw (y : X) : PMF (State d) :=
  (Draw.uniform (Tape (IntegerReverse.tapeBits d w p))).map
    (IntegerReverse.program w p width (centers y))

theorem onTape_law (read : Suffix.Tape t (p+2) → X) :
    (Draw.uniform (Tape (bits t d w p))).map (onTape t w p width centers assemble read) =
      LeafTV.leaf ((Suffix.fairTape t (p+2)).map read)
        (reverseDraw w p width centers) assemble := by
  have eq := Scalar.map_split read
    (id : Tape (IntegerReverse.tapeBits d w p) → Tape (IntegerReverse.tapeBits d w p))
    (fun y z => assemble (y, IntegerReverse.program w p width (centers y) z))
  rw [PMF.map_id, Leaf.uniform_eq (Suffix.Tape t (p+2))] at eq
  refine eq.trans ?_
  simp only [LeafTV.leaf, reverseDraw, PMF.map_comp, Function.comp_def]
  rfl

/-- Exact law on the original bit string. There is no conditioning on success. -/
theorem law :
    (Draw.uniform (Tape (bits t d w p))).map (program t fallback f w p width centers assemble) =
      LeafTV.leaf (actual t fallback f (p+2)) (reverseDraw w p width centers) assemble :=
  onTape_law t w p width centers assemble _

theorem programStatus_law :
    (Draw.uniform (Tape (bits t d w p))).map
        (programStatus t fallback f w p width centers assemble) =
      LeafTV.leaf ((Suffix.fairTape t (p+2)).map (drawStatus t fallback f))
        (fun y => reverseDraw w p width centers y.2)
        (fun yz => (yz.1.1, assemble (yz.1.2, yz.2))) :=
  onTape_law t w p width (fun y : Bool × X => centers y.2) _ _

/-- The reverse call leaves the probability of first-stage exhaustion unchanged. -/
theorem program_fallback (ht : 0 < Suffix.total t) :
    eventProb (Draw.uniform (Tape (bits t d w p)))
      {x | (programStatus t fallback f w p width centers assemble x).1 = true} =
        Weights.reject (Suffix.total t) ^ (p+2) := by
  let μ := (Suffix.fairTape t (p+2)).map (drawStatus t fallback f)
  let K := fun y : Bool × X => reverseDraw w p width centers y.2
  change eventProb _ ((programStatus t fallback f w p width centers assemble) ⁻¹'
    {y | y.1 = true}) = _
  rw [← eventProb_map, programStatus_law, LeafTV.leaf_eq_map, eventProb_map]
  change eventProb (LeafTV.joint μ K) (Prod.fst ⁻¹' {y | y.1 = true}) = _
  rw [← eventProb_map, LeafTV.joint_fst]
  unfold μ
  rw [eventProb_map]
  exact fallback_exact t fallback f (p+2) ht

end Reader

/-- One-shot form with preprocessing included. For repeated draws, pass the
same array to `program` on each tape. -/
def sample (v : Fin N → ℚ) (hN : 0 < N) (Q : ℚ) (a : ℕ) (fallback : Fin N) (f : Fin N → X)
    (w p : ℕ) (width : Fin d → ℚ) (centers : X → Fin d → State d → ℚ)
    (assemble : X × State d → Y) :
    Tape (bits (build v hN Q (a+p+3)) d w p) → Y :=
  let tab := build v hN Q (a+p+3)
  program tab fallback f w p width centers assemble

section Reverse

variable {width : Fin d → ℚ} (positive : ∀ i, 0 < width i)
    (sizes : ∀ i, ratBits (width i) ≤ w) (hp : 1 ≤ p)
    (centers : X → Fin d → State d → ℚ)

include positive sizes hp

theorem reverse_law (y : X) :
    reverseDraw w p width centers y =
      reversePMF 0 d (IntegerReverse.kernel p width (centers y)) :=
  IntegerReverse.program_law positive sizes hp _

theorem reverse_tv (y : X) :
    tvDist (reverseDraw w p width centers y)
      (reversePMF 0 d (Reverse.idealKernel width (centers y) positive)) ≤ (d : ℝ) / 2^p :=
  IntegerReverse.program_tv positive sizes hp _

/-- The exact finite adaptive kernel, including the scalar timeout atoms. -/
theorem program_law (t : Table N) (fallback : Fin N) (f : Fin N → X)
    (assemble : X × State d → Y) :
    (Draw.uniform (Tape (bits t d w p))).map (program t fallback f w p width centers assemble) =
      LeafTV.leaf (actual t fallback f (p+2))
        (fun y => reversePMF 0 d (IntegerReverse.kernel p width (centers y))) assemble := by
  rw [law, funext (reverse_law positive sizes hp centers)]

/-- Internal sampling error against the retained score law and exact Gaussian
reverse kernel. No tail or geometric hypotheses are used in this bound. -/
theorem program_tv (v : Fin N → ℚ) (hN : 0 < N) (Q : ℚ) (hQ : 0 < Q)
    (ha : N ≤ 2^a) (fallback : Fin N) (f : Fin N → X) (assemble : X × State d → Y) :
    let t := build v hN Q (a+p+3)
    tvDist ((Draw.uniform (Tape (bits t d w p))).map
      (program t fallback f w p width centers assemble))
      (LeafTV.leaf (Suffix.target v hN Q f)
        (fun y => reversePMF 0 d (Reverse.idealKernel width (centers y) positive)) assemble) ≤
      1 / 2^p + (d : ℝ) / 2^p := by
  intro t
  rw [law, LeafTV.leaf_eq_map, LeafTV.leaf_eq_map]
  refine (tvDist_map_le _ _ assemble).trans ((LeafTV.tvDist_joint_le_add _ _ _ _
    (fun y _ => reverse_tv positive sizes hp centers y)).trans ?_)
  exact add_le_add (tvDist_actual_budget v hN Q hQ ha p fallback f) le_rfl

end Reverse

#print axioms bits
#print axioms onTape
#print axioms program
#print axioms sample
#print axioms programStatus
#print axioms reverseDraw
#print axioms bits_bound
#print axioms programStatus_eq
#print axioms programStatus_of_split
#print axioms onTape_law
#print axioms law
#print axioms programStatus_law
#print axioms program_fallback
#print axioms reverse_law
#print axioms reverse_tv
#print axioms program_law
#print axioms program_tv

end CVPRelease.IntegerTable
