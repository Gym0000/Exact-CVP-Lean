import ExactCVP.ReleaseNetTape
import ExactCVP.ReleaseDecode
import ExactCVP.ReleaseNetCall
import ExactCVP.ReleaseShortBits
import ExactCVP.ReleaseWeakStable
import ExactCVP.ReleaseNetBoundsExit
import ExactCVP.ReleaseNetBoundsExamples

/-!
# Bit budgets for the optional movement experiment

* `prepare`, `accepted`, `kernel_reply`, `service_decode` and `issued_points`
  work at any height. The input to the cap is the actual transmitted wire.
* `placed` carries the estimates to the existing physically charged run,
  including committed prefixes on rejected parses.
* `sample` treats the unmodified stream, clipping calculation and final
  table together. Only the stronger `sample_short` uses independence.
* `grid` and `grid_cvp` specialize the entire experiment to public lengths.
  The bound `gridBits m n L` covers the request wire, the returned guest
  wire, and each signed magnitude and normalized output field. The complete
  vector and list lengths include signs, delimiters and status markers.

No success event, usable residue, nonzero reply or rate hypothesis enters
the support estimates. The repetition count is separated from the width
of one draw.
-/

namespace CVPRelease.NetBounds

open Spec CVP.Parameters CVP.FixedMoves
open LinftySVP.Algorithm (Program)

variable {m n L h : ℕ} {A : Basis m n} {c : NetTape.Call m n} {z : Coeff n}
  {S : Program} {T : Cost}

/-- Per-reply guarantee at the grid. The wire bound includes the complete
all-zero tuple when the guest is rejected. -/
structure GridReply (A : Basis m n) (c : NetTape.Call m n) (z : Coeff n) (L : ℕ) : Prop where
  guestWire : (answer z).length ≤ gridBits m n L
  arithmetic : DecodeBounds c z L (gridHeight m n L)
  clipping : ClipBounds A (c.decode z) (Moves.gridExponent A) L
    (outputBits L (gridHeight m n L)) (gridRadius m n L)
  output : ∀ i, (c.decode z i).natAbs.size ≤ gridBits m n L
  outputWire : (answer (c.decode z)).length ≤ n * (2 * gridBits m n L + 2) + 1
  point : ∀ i, Fields (A.mulVec (fun j => (c.decode z j : ℚ)) i)
    (gridBits m n L) (gridBits m n L)
  clipped : ∀ i, (Moves.clip A (Moves.gridExponent A) (c.decode z) i).natAbs.size ≤ gridBits m n L

theorem grid_reply (hl : (svpBits A).length ≤ L)
    (hc : RequestBounds c L (gridHeight m n L))
    (hz : z ∈ (NetCall.service S T c.query).support) : GridReply A c z L := by
  have hd := service_decode hc hz
  have hb := clip_bounds hl hd.output (gridExponent_le hl)
  have hu := hb.input.uniform
  exact ⟨(service_wire hc hz).trans (max_le (fallback_le_gridBits ..) le_rfl),
    hd, hb, hu.1, hu.1.wire, hu.2, hb.clipped.uniform.1⟩

/-- Simultaneous bounds on the issued request and every possible response.
The raw kernel is quantified independently of the clock used by the service. -/
structure GridCall (A : Basis m n) (c : NetTape.Call m n) (L : ℕ) : Prop where
  request : RequestBounds c L (gridHeight m n L)
  queryWire : (svpBits c.query).length ≤ gridBits m n L
  cap : ShortBits.cap (svpBits c.query).length ≤ gridBits m n L
  change : ∀ i j, (c.change i j).natAbs.size ≤ gridBits m n L
  query : ∀ i j, Fields (c.query i j) (gridBits m n L) (gridBits m n L)
  multiplier : c.multiplier.natAbs.size ≤ gridBits m n L
  kernel : ∀ (S : Program) (t : ℕ) (o : Option (Coeff n)),
    o ∈ (Decode.kernel S (svpBits c.query) t n).support →
      (o = none ∨ ∃ v, o = some v ∧ (answer v).length ≤ gridBits m n L) ∧
        DecodeBounds c (NetCall.unpack o) L (gridHeight m n L)
  service : ∀ (S : Program) (T : Cost) (z : Coeff n),
    z ∈ (NetCall.service S T c.query).support → GridReply A c z L

/-- Rounded-up public parameters work on every shorter tape height too. -/
theorem grid_call_le {bits : NetTape.Tape n h} (hl : (svpBits A).length ≤ L)
    (hh : h ≤ gridHeight m n L) (req : NetTape.prepare A h bits = .ask c) :
    GridCall A c L := by
  have hc := prepare_le req hl hh
  have wide : 1 + L + (gridHeight m n L + 17) ≤ gridBits m n L := by
    have he := output_le_reply L (gridHeight m n L)
    unfold outputBits imageBits productBits at he
    unfold gridBits
    omega
  refine ⟨hc, hc.grid_wire, hc.cap, fun i j => (hc.change i j).trans (by omega),
    fun i j => ⟨(hc.query i j).1.trans wide, (hc.query i j).2.trans (by omega)⟩,
    hc.multiplier.trans (by omega), ?_, fun _ _ _ hz => grid_reply hl hc hz⟩
  intro S t o ho
  have ho' := kernel_reply hc ho
  exact ⟨ho'.1, decode hc ho'.2⟩

/-- All issued calls, optional outcomes, raw draws and clipped tables use
the same public polynomials. Both implementations of the height are covered. -/
structure Envelope (A : Basis m n) (L : ℕ) : Prop where
  entries : Grid.entryBits A ≤ L
  radius : Moves.gridExponent A ≤ gridRadius m n L
  height : Weak.height A (Moves.gridExponent A) ≤ gridHeight m n L
  executableHeight : Moves.height A (Moves.gridExponent A) ≤ gridHeight m n L
  tape : NetTape.length n (Moves.height A (Moves.gridExponent A)) ≤
    tapeBits n (gridHeight m n L)
  issued : let H := Weak.height A (Moves.gridExponent A)
           ∀ (bits : NetTape.Tape n H) (c : NetTape.Call m n),
             NetTape.prepare A H bits = .ask c → GridCall A c L
  host : let H := Moves.height A (Moves.gridExponent A)
         ∀ (bits : NetTape.Tape n H) (S : Program) (T : Cost) (v : Coeff n),
           v ∈ (NetTape.program A H bits PMF.pure PMF.map (NetCall.service S T)).support →
             ClipBounds A v (Moves.gridExponent A) L (outputBits L (gridHeight m n L))
               (gridRadius m n L)
  draw : ∀ (S : Program) (T : Cost) (v : Coeff n),
    v ∈ (NetTape.draw A (NetCall.service S T) (Weak.height A (Moves.gridExponent A))).support →
      Words v (gridBits m n L)
  sample : ∀ (S : Program) (T : Cost) (d k : ℕ) (xs : List (Coeff n)),
    xs ∈ (RobustNet.sample A (NetCall.service S T) (Moves.gridExponent A) d k).support →
      SampleBounds A S T (Moves.gridExponent A) d k L (gridHeight m n L) (gridRadius m n L) xs ∧
        ∀ v ∈ 0 :: xs, Words v (gridBits m n L) ∧
          ∀ i, Fields (A.mulVec (fun j => (v j : ℚ)) i) (gridBits m n L) (gridBits m n L)

theorem envelope (hl : (svpBits A).length ≤ L) : Envelope A L := by
  have hu := gridExponent_le hl
  have hh := height_le hl
  have he := actual_height_le hl
  refine ⟨entryBits_le hl, hu, hh, he, tape_le n he,
    fun _ _ req => grid_call_le hl hh req, ?_, ?_, ?_⟩
  · intro H bits S T v hv
    exact clip_bounds hl (answer_words (bits := bits) (S := S) (T := T) hl he hv) hu
  · intro S T v hv
    exact (point_bounds hl (draw_words hl hh hv)).uniform.1
  · intro S T d k xs hx
    have hs := sample_le hl hh hu hx
    exact ⟨hs, fun v hv => (hs.kept v hv).uniform⟩

/-- Main theorem with the exact SVP basis wire length. -/
theorem grid (A : Basis m n) : Envelope A (svpBits A).length := envelope le_rfl

/-- The same widths using only the length of the original CVP instance. -/
theorem grid_cvp (A : Basis m n) (t : Fin m → ℚ) : Envelope A (cvpBits A t).length :=
  envelope (cvp_length A t)

/-- A single-variable majorant. First bound all three dimensions by their
sum, then expand only the degree-six expression inside the fourth power. -/
theorem gridBits_le (m n L : ℕ) : gridBits m n L ≤ 16384 * (m + n + L + 4)^24 := by
  let x := m + n + L
  have hm : m ≤ x := by unfold x; omega
  have hn : n ≤ x := by unfold x; omega
  have hl : L ≤ x := by unfold x; omega
  have height : gridHeight m n L ≤ gridHeight x x x := by
    unfold gridHeight gridRadius
    dsimp only
    gcongr
  have bound (y : ℕ) : y + gridHeight y y y + 1 ≤ 4 * (y + 4)^6 := by
    unfold gridHeight gridRadius
    dsimp only
    ring_nf
    omega
  rw [gridBits, replyBits_eq]
  calc
    _ ≤ 64 * (x + gridHeight x x x + 1)^4 := by gcongr
    _ ≤ 64 * (4 * (x + 4)^6)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bound x) _)
    _ = 16384 * (x + 4)^24 := by
      rw [mul_pow, ← pow_mul, ← Nat.mul_assoc]
      norm_num

/-- A degree certificate for the common grid width polynomial. -/
theorem grid_polynomial :
    ∃ p : Polynomial ℕ, p.natDegree = 24 ∧
      ∀ m n L, gridBits m n L ≤ p.eval (m + n + L) := by
  refine ⟨Polynomial.C 16384 * (Polynomial.X + Polynomial.C 4)^24, ?_, ?_⟩
  · rw [Polynomial.natDegree_C_mul (by decide), Polynomial.natDegree_pow,
      Polynomial.natDegree_X_add_C, Nat.mul_one]
  · intro m n L
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X] using gridBits_le m n L

/-- Uniform bound on any one complete wire, including an m-coordinate
rational point or an n-coordinate signed tuple with its status bit. -/
def gridWireBits (m n L : ℕ) : ℕ := (m + n + 1) * (4 * gridBits m n L + 4)

theorem gridWireBits_le (m n L : ℕ) :
    gridWireBits m n L ≤ 65540 * (m + n + L + 4)^25 := by
  have hw := gridBits_le m n L
  have hp : 0 < (m + n + L + 4)^24 := by positivity
  calc
    _ ≤ (m + n + L + 4) * (65540 * (m + n + L + 4)^24) :=
      Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by rw [mul_left_comm, ← pow_succ']

theorem PointBounds.grid_wires {v : Coeff n}
    (hv : PointBounds A v L (outputBits L (gridHeight m n L))) :
    (answer v).length ≤ gridWireBits m n L ∧
      (CVPBase.Encoding.encode (fractions
        (List.ofFn (A.mulVec (fun j => (v j : ℚ)))))).length ≤ gridWireBits m n L := by
  have he : 1 + L + outputBits L (gridHeight m n L) ≤ gridBits m n L :=
    output_le_reply ..
  constructor
  · refine hv.wire.trans ?_
    rw [gridWireBits, Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  · refine hv.pointWire.trans ?_
    unfold pointBits gridWireBits
    exact Nat.mul_le_mul (by omega) (by omega)

/-- Common whole-wire budget for a single call on the actual grid.
The pair of point bounds covers both sides of the clipping test. -/
theorem GridCall.wires (hc : GridCall A c L)
    (hz : z ∈ (NetCall.service S T c.query).support) :
    let b := gridWireBits m n L
    let v := c.decode z
    let w := Moves.clip A (Moves.gridExponent A) v
    (svpBits c.query).length ≤ b ∧ (answer z).length ≤ b ∧
      (answer v).length ≤ b ∧ (answer w).length ≤ b ∧
      (CVPBase.Encoding.encode (fractions
        (List.ofFn (A.mulVec (fun j => (v j : ℚ)))))).length ≤ b ∧
      (CVPBase.Encoding.encode (fractions
        (List.ofFn (A.mulVec (fun j => (w j : ℚ)))))).length ≤ b := by
  have hb : gridBits m n L ≤ gridWireBits m n L := by
    rw [gridWireBits, Nat.succ_mul]
    omega
  have hr := hc.service S T z hz
  have raw := hr.clipping.input.grid_wires
  have kept := hr.clipping.clipped.grid_wires
  exact ⟨hc.queryWire.trans hb, hr.guestWire.trans hb, raw.1, kept.1, raw.2, kept.2⟩

/-- Direct interface to the bound on the executable host's saved data. -/
theorem grid_issued {bits : NetTape.Tape n (Moves.height A (Moves.gridExponent A))}
    (req : NetTape.prepare A (Moves.height A (Moves.gridExponent A)) bits = .ask c) :
    GridCall A c (svpBits A).length :=
  grid_call_le le_rfl (actual_height_le le_rfl) req

/-- The actual repeated driver, with an arbitrary guest and observation clock. -/
theorem grid_program {d k : ℕ} {xs : List (Coeff n)}
    (hx : xs ∈ (RobustNet.program A (Moves.gridExponent A) d k
      (Draw.fairBits (NetTape.length n (Moves.height A (Moves.gridExponent A))))
      (NetCall.service S T)).support) :
    let L := (svpBits A).length
    SampleBounds A S T (Moves.gridExponent A) d k L (gridHeight m n L) (gridRadius m n L) xs ∧
      ∀ v ∈ 0 :: xs, Words v (gridBits m n L) := by
  rw [RobustNet.program_law] at hx
  have hs := (grid A).sample S T d k xs hx
  exact ⟨hs.1, fun v hv => (hs.2 v hv).1⟩

/- Executable bounds, host programs and the supplied physical decoder. -/
#print axioms queryBits
#print axioms replyBits
#print axioms productBits
#print axioms imageBits
#print axioms outputBits
#print axioms pointBits
#print axioms sumBits
#print axioms rowBits
#print axioms scoreBits
#print axioms testBits
#print axioms rowTerm
#print axioms squareRow
#print axioms countBound
#print axioms gridRadius
#print axioms gridHeight
#print axioms gridBits
#print axioms gridWireBits
#print axioms tapeBits
#print axioms NetTape.prepare
#print axioms NetTape.Call.decode
#print axioms NetTape.program
#print axioms NetCall.unpack
#print axioms Decode.text
#print axioms Decode.code
#print axioms ShortBits.cap
#print axioms Moves.gridExponent
#print axioms Moves.height
#print axioms Moves.keep
#print axioms RobustNet.program

/- Mathematical predicates, observation of sparse memory and proofs. -/
#print axioms Words
#print axioms Fields
#print axioms PairBound
#print axioms Decode.observe
#print axioms prepare
#print axioms accepted
#print axioms kernel_reply
#print axioms service_words
#print axioms service_payload
#print axioms service_wire_of_rows
#print axioms issued
#print axioms issued_points
#print axioms change_column
#print axioms placed
#print axioms draw_point
#print axioms sample
#print axioms sample_short
#print axioms program
#print axioms kernel_zero_length
#print axioms unpack_fallback
#print axioms rank_zero
#print axioms sample_rank_zero
#print axioms wrong_noncanonical
#print axioms negative_zero
#print axioms capacity_edge
#print axioms clip_edge
#print axioms height_eq
#print axioms grid
#print axioms grid_cvp
#print axioms grid_polynomial
#print axioms gridWireBits_le
#print axioms GridCall.wires
#print axioms grid_issued
#print axioms grid_program

end CVPRelease.NetBounds
