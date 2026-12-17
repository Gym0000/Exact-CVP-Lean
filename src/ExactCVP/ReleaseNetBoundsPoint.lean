import ExactCVP.ReleaseNetBoundsDecode

/-!
# Rational coordinates of the returned point

The basis wire pays for all denominators of a row together. The bound for
a normalized partial sum follows by zeroing the omitted coefficients. This
keeps the original basis and does not require an independent set of columns.
-/

namespace CVPRelease.NetBounds

open Spec CVP.Parameters CVP.FixedMoves CVPBase.Distance
open LinftySVP.Algorithm (Program)

variable {m n L H w : ℕ} {A : Basis m n} {v z : Coeff n} {c : NetTape.Call m n}
  {S : Program} {T : Cost}

/-- Both fields together already fit in the basis wire. -/
theorem input_fields (hl : (svpBits A).length ≤ L) (i : Fin m) (j : Fin n) :
    (A i j).num.natAbs.size + (A i j).den.size ≤ L := by
  have he := (Finset.single_le_sum (s := Finset.univ)
    (f := fun k => Wire.fractionLength (A i k)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans ((Rect.row_length_le A i).trans hl)
  rw [Wire.fractionLength_eq] at he
  omega

/-- Raw final pair before gcd reduction in the row builder. -/
theorem row_accumulator (hl : (svpBits A).length ≤ L) (hv : Words v w) (i : Fin m) :
    (Forced.computeEntry (A i) v).num.natAbs.size ≤ 1 + L + w ∧
      (Forced.computeEntry (A i) v).den.size ≤ 1 + L := by
  have hw := Rect.accumulator_width (A i) v hv
  have hs := (Rect.row_length_le A i).trans hl
  exact ⟨hw.2.trans (by omega), hw.1.trans (by omega)⟩

theorem row_fields (hl : (svpBits A).length ≤ L) (hv : Words v w) (i : Fin m) :
    Fields (A.mulVec (fun j => (v j : ℚ)) i) (1 + L + w) (1 + L) := by
  have h := Forced.computeEntry_spec (A i) v
  have hr := Rect.toRat_width _ h.1
  have hw := row_accumulator hl hv i
  rw [Forced.Entry.toRat_eq _ h.1, h.2] at hr
  exact ⟨hr.1.trans hw.1, hr.2.trans hw.2⟩

theorem row_partial (hl : (svpBits A).length ≤ L) (hv : Words v w)
    (i : Fin m) (js : Finset (Fin n)) :
    Fields (∑ j ∈ js, A i j * (v j : ℚ)) (1 + L + w) (1 + L) := by
  let u : Coeff n := fun j => if j ∈ js then v j else 0
  have hu : Words u w := by
    intro j
    unfold u
    split
    · exact hv j
    · exact Nat.zero_le _
  have eq : A.mulVec (fun j => (u j : ℚ)) i = ∑ j ∈ js, A i j * (v j : ℚ) := by
    simp [Matrix.mulVec, dotProduct, u, Finset.sum_ite_mem]
  rw [← eq]
  exact row_fields hl hu i

/-- The cost of the list of normalized rational coordinates in row order. -/
def pointBits (m L w : ℕ) : ℕ := m * (2 * ((1 + L + w) + (1 + L)) + 4)

/-- The identical rational point whose real image occurs in the net law. -/
structure PointBounds (A : Basis m n) (v : Coeff n) (L w : ℕ) : Prop where
  words : Words v w
  wire : (answer v).length ≤ n * (2*w + 2) + 1
  product : ∀ i j, ((A i j).num * v j).natAbs.size ≤ L + w
  term : ∀ i j, Fields (A i j * (v j : ℚ)) (1 + L + w) (1 + L)
  partialSum : ∀ i (js : Finset (Fin n)),
    Fields (∑ j ∈ js, A i j * (v j : ℚ)) (1 + L + w) (1 + L)
  coordinate : ∀ i, Fields (A.mulVec (fun j => (v j : ℚ)) i) (1 + L + w) (1 + L)
  pointWire : (CVPBase.Encoding.encode
    (fractions (List.ofFn (A.mulVec (fun j => (v j : ℚ)))))).length ≤ pointBits m L w

theorem point_bounds (hl : (svpBits A).length ≤ L) (hv : Words v w) :
    PointBounds A v L w := by
  refine ⟨hv, hv.wire, ?_, ?_, row_partial hl hv, row_fields hl hv, ?_⟩
  · intro i j
    have h := input_fields hl i j
    exact (mul_size ..).trans (Nat.add_le_add (by omega) (hv j))
  · intro i j
    simpa only [Finset.sum_singleton] using row_partial hl hv i {j}
  · rw [Wire.encode_fractions_length, List.map_ofFn, List.sum_ofFn]
    let b := 2 * ((1 + L + w) + (1 + L)) + 4
    have he (i : Fin m) : Wire.fractionLength (A.mulVec (fun j => (v j : ℚ)) i) ≤ b := by
      obtain ⟨ha, hb⟩ := row_fields hl hv i
      rw [Wire.fractionLength_eq]
      unfold b
      omega
    exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => he i).trans_eq
      (by simp [pointBits, b])

theorem PointBounds.real (hv : PointBounds A v L w) (i : Fin m) :
    ∃ q : ℚ, point A v i = (q : ℝ) ∧ Fields q (1 + L + w) (1 + L) :=
  ⟨_, rfl, hv.coordinate i⟩

/-- The same row lemma covers the products and rational partial sums in
each of the columns that form the transmitted request. -/
theorem change_column (hl : (svpBits A).length ≤ L) (hc : RequestBounds c L H) (j : Fin n) :
    PointBounds A (fun k => c.change k j) L (H + 17) :=
  point_bounds hl (fun i => hc.change i j)

/-- Uniform bounds before and after removing content and choosing the sign,
and after the actual signed multiplier. The first point is the guest point. -/
theorem issued_points {bits : NetTape.Tape n H}
    (req : NetTape.prepare A H bits = .ask c)
    (hz : z ∈ (NetCall.service S T c.query).support) :
    let L := (svpBits A).length
    point c.query z = point A (Forced.computeImage c.change z) ∧
    PointBounds c.query z (queryBits L H) (replyBits L H / 2) ∧
    PointBounds A (Forced.computeImage c.change z) L (imageBits L H) ∧
    PointBounds A (Forced.computeDecode c.change z) L (imageBits L H) ∧
    PointBounds A (c.decode z) L (outputBits L H) := by
  obtain ⟨hc, hd⟩ := issued req hz
  refine ⟨?_, point_bounds hc.wire hd.reply, point_bounds le_rfl hd.image,
    point_bounds le_rfl hd.oriented, point_bounds le_rfl hd.output⟩
  rw [(NetTape.prepare_rank A req).2.1, Forced.computeImage_eq, Isometry.queryMatrix_point]

end CVPRelease.NetBounds
