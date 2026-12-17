import ExactCVP.ReleaseInputBoundsPowers

/-!
# The optional movement net after greedy preprocessing

The height, tape, changes, wires and clipping threshold all use the
original CVP length. Repetitions retain their separate exponential factor.
-/

namespace CVPRelease.InputBounds

open Spec (Basis Coeff svpBits answer)
open Spine (Fits)
open LinftySVP.Algorithm (Program)
open CVP.Parameters (Cost Schedule hot)
open NetBounds (gridHeight gridRadius gridBits gridWireBits outputBits testBits)

variable {m n k L : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {s : CVPBase.LLLState m n}
  {S : Program} {U : Cost}

/-- The product of the dimensions is paid by the *original* payload.
This saves one power of L in the two nested unreduced folds. -/
theorem clip_width (hm : m ≤ L) (hn : n ≤ L) (hc : m * n + m ≤ L) :
    let l := basisWire L
    testBits m n l (outputBits l (gridHeight m n l)) (gridRadius m n l) ≤ W L := by
  intro l
  let w := outputBits l (gridHeight m n l)
  have he : 1 + l + w ≤ 5184 * base L ^ 40 :=
    (NetBounds.output_le_reply ..).trans (movementBits_poly hm hn)
  have ht : m * n * (1 + l + w) ≤ 5184 * base L ^ 41 := by
    calc
      _ ≤ base L * (5184 * base L ^ 40) := Nat.mul_le_mul (to_base (by omega : m*n ≤ L)) he
      _ = _ := by rw [mul_left_comm, ← pow_succ']
  have h1 := one_le_power L 41
  have hm' := (to_base hm).trans (le_power L (d := 41) (by decide))
  have hr : gridRadius m n l ≤ 74 * base L ^ 41 :=
    (radius_poly hm hn).trans (Nat.mul_le_mul_left _ (base_pow L (by decide)))
  calc
    _ = 2 * (gridRadius m n l + 1) + (2 * (m*n*(1+l+w)) + 3*m + 1) := by
      unfold testBits NetBounds.scoreBits NetBounds.rowBits NetBounds.sumBits w
      ring
    _ ≤ 10522 * base L ^ 41 := by omega
    _ ≤ _ := power_le_W L (by decide) (by decide)

theorem draw_count {H : ℕ} (hh : H ≤ base L ^ 10) (d : ℕ) :
    Moves.repetitions H d 4 ≤ W L * 2^(132*d) := by
  have high : 17 ≤ base L ^ 10 :=
    (by decide : 17 ≤ 4^10).trans (Nat.pow_le_pow_left (by unfold base; omega) _)
  refine (WeakStable.count ..).trans (Nat.mul_le_mul_right _ ?_)
  calc
    _ ≤ 75497472 * (2 * base L ^ 10) * (2 * base L ^ 10)^2 * (2 * base L ^ 10) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
        (Nat.pow_le_pow_left (by omega) _)) (by omega)
    _ = 1207959552 * base L ^ 40 := by ring
    _ ≤ _ := power_le_W L (by decide) (by decide)

/-- All arithmetic budgets supplied to the actual grid call library. -/
structure Movement (A : Basis m n) (L : ℕ) : Prop where
  envelope : NetBounds.Envelope A (basisWire L)
  input : (svpBits A).length ≤ basisWire L
  radius : Moves.gridExponent A ≤ W L
  shortHeight : gridHeight m n (basisWire L) ≤ base L ^ 10
  height : Moves.height A (Moves.gridExponent A) ≤ W L
  tape : NetTape.length n (Moves.height A (Moves.gridExponent A)) ≤ W L
  fields : gridBits m n (basisWire L) ≤ W L
  wires : gridWireBits m n (basisWire L) ≤ W L
  clipping : let l := basisWire L
             testBits m n l (outputBits l (gridHeight m n l)) (gridRadius m n l) ≤ W L
  repetitions : ∀ d, Moves.repetitions (Moves.height A (Moves.gridExponent A)) d 4 ≤
    W L * 2^(132*d)

theorem Input.movement (h : Input B t L) (st : StateBounds B s L k) :
    Movement s.basis L := by
  have env := NetBounds.envelope st.wire
  have hh := movementHeight_poly h.rows h.cols
  have ha := env.executableHeight.trans hh
  exact ⟨env, st.wire, (env.radius.trans (radius_poly h.rows h.cols)).trans
    (power_le_W L (by decide) (by decide)), hh, ha.trans (pow_le_W L (by decide)),
    (env.tape.trans (movementTape_poly h.rows h.cols)).trans
      (power_le_W L (by decide) (by decide)),
    (movementBits_poly h.rows h.cols).trans (power_le_W L (by decide) (by decide)),
    movementWire_poly h.rows h.cols, clip_width h.rows h.cols h.entries, draw_count ha⟩

/-- One transmitted request including the saved change and multiplier,
and the wires before and after clipping for any supported service reply. -/
theorem Movement.issued (h : Movement A L)
    {bits : NetTape.Tape n (Moves.height A (Moves.gridExponent A))}
    {c : NetTape.Call m n}
    (req : NetTape.prepare A (Moves.height A (Moves.gridExponent A)) bits = .ask c) :
    NetBounds.GridCall A c (basisWire L) ∧
    (svpBits c.query).length ≤ W L ∧ ShortBits.cap (svpBits c.query).length ≤ W L ∧
    (∀ i j, Fits (W L) (c.query i j)) ∧
    (∀ i j, (c.change i j).natAbs.size ≤ W L) ∧ c.multiplier.natAbs.size ≤ W L ∧
    ∀ (G : Program) (T : Cost) (z : Coeff n), z ∈ (NetCall.service G T c.query).support →
      (answer z).length ≤ W L ∧ (answer (c.decode z)).length ≤ W L ∧
      (answer (Moves.clip A (Moves.gridExponent A) (c.decode z))).length ≤ W L := by
  have call := NetBounds.grid_call_le h.input h.envelope.executableHeight req
  refine ⟨call, call.queryWire.trans h.fields, call.cap.trans h.fields,
    fun i j => (fits_of_size (call.query i j)).mono h.fields,
    fun i j => (call.change i j).trans h.fields, call.multiplier.trans h.fields, ?_⟩
  intro G T z hz
  obtain ⟨_, guest, decoded, clipped, _⟩ := call.wires hz
  exact ⟨guest.trans h.wires, decoded.trans h.wires, clipped.trans h.wires⟩

/-- The actual shared list used by the driver. Every retained vector,
the distinguished zero, and every normalized coordinate are covered. -/
theorem Movement.moving (h : Movement A L) (c : Schedule) {xs : List (Coeff n)}
    (hx : xs ∈ (ForestInput.moving A RecPlan.fair (NetCall.service S U) c 4).support) :
    xs.length ≤ W L * 2^(132 * hot c n) ∧
    ∀ v ∈ 0 :: xs, NetBounds.Words v (W L) ∧ (answer v).length ≤ W L ∧
      (∀ i, Fits (W L) (A.mulVec (fun j => (v j : ℚ)) i)) ∧
      (CVPBase.Encoding.encode
        (Spec.fractions (List.ofFn (A.mulVec (fun j => (v j : ℚ)))))).length ≤ W L := by
  rw [ForestInput.moving_law] at hx
  obtain ⟨sample, each⟩ := h.envelope.sample S U (hot c n) 4 xs hx
  refine ⟨sample.length.trans_le (draw_count (h.envelope.height.trans h.shortHeight) _), ?_⟩
  intro v hv
  obtain ⟨words, point⟩ := each v hv
  obtain ⟨vec, wire⟩ := (sample.kept v hv).grid_wires
  exact ⟨words.mono h.fields, vec.trans h.wires, fun i => (fits_of_size (point i)).mono h.fields,
    wire.trans h.wires⟩

#print axioms clip_width
#print axioms draw_count
#print axioms Input.movement
#print axioms Movement.issued
#print axioms Movement.moving

end CVPRelease.InputBounds
