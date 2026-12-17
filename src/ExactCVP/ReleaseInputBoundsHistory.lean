import ExactCVP.ReleaseInputBoundsGreedy

/-!
# The actual adaptive query wires and their reply quotas

The query bound holds before the next batch is drawn. A supported history
additionally identifies the observation clock at each call. No bound on an
arbitrary clock is part of the arithmetic statement.
-/

namespace CVPRelease.InputBounds

open Spec (Basis Coeff cvpBits svpBits answer)
open CVPBase (LLLState)
open CVP.Parameters (Cost)
open LinftySVP.Algorithm (Program bits)
open Spine (Fits)

variable {m n r L : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {s : LLLState m n} {S : Program} {U : Cost} {x : Greedy.Tapes n}

/-- An actual positive-rank request, with a bound on every accepted reply
of the decoder at *any* observation time. -/
structure Request (Q : Basis m r) (L : ℕ) : Prop where
  positive : 0 < r
  legal : LinearIndependent ℚ Q.col
  fields : ∀ i j, Fits (W L) (Q i j)
  wire : (svpBits Q).length ≤ base L ^ 8
  length : (svpBits Q).length ≤ W L
  quota : ShortBits.cap (svpBits Q).length ≤ W L
  decoded : ∀ (G : Program) (a : ℕ) (z : Coeff r),
    some z ∈ (Decode.kernel G (svpBits Q) a r).support →
      (answer z).length ≤ ShortBits.cap (svpBits Q).length ∧
      (answer z).length ≤ W L ∧ ∀ j, 2 * (z j).natAbs.size + 3 ≤ W L

theorem quota_le {l : ℕ} (h : l ≤ base L ^ 8) : ShortBits.cap l ≤ base L ^ 16 := by
  rw [ShortBits.cap_eq]
  exact (Nat.pow_le_pow_left h 2).trans_eq (pow_mul (base L) 8 2).symm

theorem request_of_wire {Q : Basis m r} (hp : 0 < r) (hq : LinearIndependent ℚ Q.col)
    (hw : (svpBits Q).length ≤ base L ^ 8) : Request Q L := by
  have len := hw.trans (pow_le_W L (by decide))
  have cap := (quota_le hw).trans (pow_le_W L (by decide))
  refine ⟨hp, hq, ?_, hw, len, cap, ?_⟩
  · intro i j
    have h := NetBounds.input_fields len i j
    exact fits_of_size (by omega)
  · intro G a z hz
    have hd : (answer z).length ≤ ShortBits.cap (svpBits Q).length := by
      rw [Wire.answer_length, ShortBits.cap_eq]
      exact Decode.kernel_widths hp hz
    have ht := hd.trans cap
    refine ⟨hd, ht, ?_⟩
    rw [Wire.answer_length] at ht
    exact SVPBoost.coordinate_width ht

/-- Data computed at a particular greedy step. The certificate also retains
the unreduced pivot update, the descending pass and its local change. -/
structure Step (B : Basis m n) (x : Greedy.Tapes n) (L : ℕ) (i : Fin n) : Prop where
  bounds : FlagBound.QueryBounds B (Greedy.changes B x) L i
  request : Request (Greedy.query B x i) L
  winner : (answer (Greedy.winner B x i)).length ≤ W L
  winnerFields : ∀ j, 2 * (Greedy.winner B x i j).natAbs.size + 2 ≤ W L
  pivot : ∀ r j, (Greedy.changes B x i r j).natAbs.size ≤ W L
  raw : ∀ r j, Fits (W L)
    (FlagStep.update (Greedy.replay B x i.val).basis i (Greedy.changes B x i) r j)
  pass : ∀ r j, 2 * bits ((CVPBase.lllReducePass
    (FlagStep.update (Greedy.replay B x i.val).basis i (Greedy.changes B x i))).2 r j) + 2 ≤ W L
  localChange : ∀ r j, 2 * bits ((FlagStep.step (Greedy.replay B x i.val).basis i
    (Greedy.changes B x i)).change r j) + 2 ≤ W L

theorem Input.step (h : Input B t L) (x : Greedy.Tapes n) (i : Fin n) : Step B x L i := by
  have q := (accepted h.independent x).query h.independent h.matrix i
  have small (d : ℕ) (hd : d ≤ 41) : 2 * FlagBound.scale m n L ^ d ≤ W L :=
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h.scale d)).trans
      (power_le_W L hd (by decide))
  have win := q.selected Greedy.tie (x i)
  rw [← Greedy.replay_eq_run] at win
  have eight := h.power (d := 8) (by decide)
  refine ⟨q, ?_, win.2.2.2.trans (h.power (by decide)),
    fun j => (win.2.2.1 j).trans eight, fun r j => (q.pivot r j).trans eight, ?_, ?_, ?_⟩
  · rw [Greedy.query_eq_queryAt]
    exact request_of_wire q.legal.1 q.legal.2 (q.length.trans (Nat.pow_le_pow_left h.scale 8))
  · rw [Greedy.replay_eq_run]
    exact fun r j => (q.raw r j).mono (small 8 (by decide))
  · rw [Greedy.replay_eq_run]
    exact fun r j => (q.pass r j).trans (small 10 (by decide))
  · rw [Greedy.replay_eq_run]
    exact fun r j => (q.change r j).trans (h.power (by decide))

/-- A request at a reached state, with no hypothesis about later states. -/
theorem prefix_request (hB : LinearIndependent ℚ B.col) (t : Fin m → ℚ) (i : Fin n)
    (hs : s ∈ (Greedy.prefixLaw B (Driver.rounds n) S U i.val).support) :
    Request (Projector.image s.basis i.val) (cvpBits B t).length := by
  rw [Greedy.prefixLaw_eq_map B _ S U i.isLt.le, PMF.mem_support_map_iff] at hs
  obtain ⟨x, _, rfl⟩ := hs
  exact ((input hB t).step x i).request

/-- The exact ordered single-call support condition used by the driver. -/
def Realized (B : Basis m n) (S : Program) (U : Cost) (x : Greedy.Tapes n) : Prop :=
  ∀ i : Fin n, (x i).length = Driver.rounds n ∧
    ∀ y ∈ x i, y ∈ (Greedy.decodedCall S U (n-i.val) (Greedy.query B x i)).support

theorem Realized.prefix (hx : Realized B S U x) {k : ℕ} (hk : k ≤ n) :
    Greedy.replay B x k ∈ (Greedy.prefixLaw B (Driver.rounds n) S U k).support :=
  Greedy.replay_supported B _ S U x hk fun i _ => hx i

theorem Realized.count (hx : Realized B S U x) :
    (∑ i, (x i).length) = n * Driver.rounds n := by
  simp only [fun i => (hx i).1, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Compute the length without allocating the signed bit stream. -/
def requestLength (A : Basis m n) : ℕ :=
  2 * (ShortBits.width m + ShortBits.width n) + 4 +
    (2 * (ShortBits.numBits A + ShortBits.denBits A) + 4 * (m * n))

theorem requestLength_eq (A : Basis m n) : requestLength A = (svpBits A).length := by
  rw [requestLength, ShortBits.svp_length_eq, ShortBits.width_eq, ShortBits.width_eq]

/-- Count all target denominators as well as the basis and target numerators. -/
def publicLength (B : Basis m n) (t : Fin m → ℚ) : ℕ :=
  requestLength B + (2 * (ShortBits.targetBits t +
    ShortBits.sumNat fun i => ShortBits.width (t i).den) + 4 * m)

theorem publicLength_eq (B : Basis m n) (t : Fin m → ℚ) :
    publicLength B t = (cvpBits B t).length := by
  simp only [publicLength, requestLength_eq, ShortBits.sumNat_eq, ShortBits.width_eq,
    ShortBits.cvp_length_eq]

/-- Total reserved bits for all request wires and their individual parser caps. -/
def wireQuota (B : Basis m n) (x : Greedy.Tapes n) : ℕ :=
  ShortBits.sumNat fun i =>
    let l := requestLength (Greedy.query B x i)
    (x i).length * (l + ShortBits.cap l)

theorem wireQuota_eq (B : Basis m n) (x : Greedy.Tapes n) :
    wireQuota B x = ∑ i, (x i).length * ((svpBits (Greedy.query B x i)).length +
      ShortBits.cap (svpBits (Greedy.query B x i)).length) := by
  simp only [wireQuota, ShortBits.sumNat_eq, requestLength_eq]

theorem Input.rounds (h : Input B t L) : Driver.rounds n ≤ base L :=
  (Nat.add_le_add_right h.cols 3).trans (le_base L)

theorem Input.calls (h : Input B t L) : n * Driver.rounds n ≤ base L ^ 2 := by
  rw [sq]
  exact Nat.mul_le_mul ((Nat.le_add_right n 3).trans h.rounds) h.rounds

theorem Input.quota (h : Input B t L) (hx : Realized B S U x) : wireQuota B x ≤ W L := by
  rw [wireQuota_eq]
  have term (i : Fin n) :
      (svpBits (Greedy.query B x i)).length + ShortBits.cap (svpBits (Greedy.query B x i)).length
        ≤ 2 * base L ^ 16 := by
    have hl := (h.step x i).request.wire
    rw [two_mul]
    exact Nat.add_le_add (hl.trans (base_pow L (by decide))) (quota_le hl)
  calc
    _ ≤ ∑ i, (x i).length * (2 * base L ^ 16) :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (term i)
    _ = (n * Driver.rounds n) * (2 * base L ^ 16) := by rw [← Finset.sum_mul, hx.count]
    _ ≤ base L ^ 2 * (2 * base L ^ 16) := Nat.mul_le_mul_right _ h.calls
    _ = 2 * base L ^ 18 := by rw [mul_left_comm, ← pow_add]
    _ ≤ W L := power_le_W L (by decide) (by decide)

/-- Complete path information in original units, including losing replies. -/
structure History (B : Basis m n) (S : Program) (U : Cost) (x : Greedy.Tapes n) (L : ℕ) : Prop where
  realized : Realized B S U x
  accepted : FlagBound.Accepted B (Greedy.changes B x)
  states : ∀ k, StateBounds B (Greedy.replay B x k) L k
  steps : ∀ i, Step B x L i
  rounds : Driver.rounds n ≤ W L
  count : (∑ i, (x i).length) = n * Driver.rounds n
  calls : n * Driver.rounds n ≤ W L
  quota : wireQuota B x ≤ W L
  replies : ∀ i z, some z ∈ x i → (answer z).length ≤ W L ∧
    ∀ j, 2 * (z j).natAbs.size + 3 ≤ W L

theorem Input.history (h : Input B t L) (hx : Realized B S U x) : History B S U x L := by
  refine ⟨hx, accepted h.independent x, h.state x, h.step x, h.rounds.trans (base_le_W L),
    hx.count, h.calls.trans (pow_le_W L (by decide)), h.quota hx, ?_⟩
  intro i z hz
  exact ((h.step x i).request.decoded S _ z ((hx i).2 (some z) hz)).2

/-- Universal over actual histories, including distinct paths with equal outputs. -/
theorem history_bounds (hB : LinearIndependent ℚ B.col) (t : Fin m → ℚ)
    (hx : x ∈ (Greedy.history B (Driver.rounds n) S U n).support) :
    History B S U x (cvpBits B t).length :=
  (input hB t).history fun i => Greedy.tape_support B x i _ S U hx

/-- Recover the ordered supported batches directly from the public law. -/
theorem replay_bounds (hB : LinearIndependent ℚ B.col) (t : Fin m → ℚ)
    (hs : s ∈ (Greedy.law B (Driver.rounds n) S U).support) :
    ∃ x : Greedy.Tapes n, Greedy.replay B x n = s ∧ History B S U x (cvpBits B t).length := by
  obtain ⟨x, he, hx⟩ := (Greedy.support_iff B _ S U s).mp hs
  exact ⟨x, he, (input hB t).history hx⟩

#print axioms requestLength
#print axioms publicLength
#print axioms wireQuota
#print axioms quota_le
#print axioms requestLength_eq
#print axioms publicLength_eq
#print axioms wireQuota_eq
#print axioms request_of_wire
#print axioms Input.step
#print axioms prefix_request
#print axioms Realized.prefix
#print axioms Realized.count
#print axioms Input.rounds
#print axioms Input.calls
#print axioms Input.quota
#print axioms Input.history
#print axioms history_bounds
#print axioms replay_bounds

end CVPRelease.InputBounds
