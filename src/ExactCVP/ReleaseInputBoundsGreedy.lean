import ExactCVP.ReleaseDriver
import ExactCVP.ReleaseFlagBound
import ExactCVP.ReleaseNetBounds
import ExactCVP.ReleaseSvcRate
import ExactCVP.ReleaseWarmTargets

/-!
# Greedy preprocessing in the original CVP length

The argument of every public budget is the length before any basis change.
An arbitrary replay suffices for the arithmetic of the states and queries.
Only the bounds on the number and size of the proposed replies use the
support of the actual decoder.
-/

namespace CVPRelease.InputBounds

open Spec (Basis cvpBits svpBits rows)
open CVPBase (LLLState)
open CVP.Parameters (Cost)
open LinftySVP.Algorithm (Program)
open Spine (Fits)

/-- A common base for the small powers in the preprocessing estimates. -/
def base (L : ℕ) : ℕ := 4 * (L + 1)

/-- Length allowed for a whole basis wire after any number of greedy steps. -/
def basisWire (L : ℕ) : ℕ := Nat.pow (base L) 5

/-- A single budget for all inputs to the table construction, including
the complete wires used by one movement call. -/
def W (L : ℕ) : ℕ := Nat.pow 2 40 * Nat.pow (base L) 41

theorem W_def (L : ℕ) : W L = 2^40 * base L ^ 41 := rfl

theorem W_eq (L : ℕ) : W L = (2^40 * 4^41) * (L + 1)^41 := by
  rw [W_def, base]
  rw [mul_pow, mul_assoc]

theorem W_polynomial :
    ∃ p : Polynomial ℕ, p.natDegree = 41 ∧ ∀ L, p.eval L = W L := by
  refine ⟨Polynomial.C (2^40 * 4^41) * (Polynomial.X + Polynomial.C 1)^41, ?_, ?_⟩
  · rw [Polynomial.natDegree_C_mul (by positivity), Polynomial.natDegree_pow,
      Polynomial.natDegree_X_add_C, Nat.mul_one]
  · intro L
    rw [W_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]

theorem W_rate : CVP.Parameters.HasRate (fun _ L => W L) 0 :=
  CVP.Parameters.HasRate.poly (2^40 * 4^41) 41 (fun _ L => (W_eq L).le)

theorem base_pos (L : ℕ) : 0 < base L := by unfold base; omega

theorem le_base (L : ℕ) : L + 3 ≤ base L := by unfold base; omega

theorem base_pow {a b : ℕ} (L : ℕ) (h : a ≤ b) :
    base L ^ a ≤ base L ^ b := Nat.pow_le_pow_right (base_pos L) h

theorem power_le_W {a k : ℕ} (L : ℕ) (ha : a ≤ 41) (hk : k ≤ 2^40) :
    k * base L ^ a ≤ W L := Nat.mul_le_mul hk (base_pow L ha)

theorem pow_le_W {a : ℕ} (L : ℕ) (ha : a ≤ 41) : base L ^ a ≤ W L :=
  (base_pow L ha).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem base_le_W (L : ℕ) : base L ≤ W L := by
  simpa only [pow_one] using pow_le_W (a := 1) L (by decide)

theorem length_le_W (L : ℕ) : L ≤ W L :=
  (Nat.le_add_right L 3).trans ((le_base L).trans (base_le_W L))

theorem basisWire_le (L : ℕ) : basisWire L ≤ W L := pow_le_W L (by decide)

theorem fits_of_size {q : ℚ} {b : ℕ}
    (h : q.num.natAbs.size ≤ b ∧ q.den.size ≤ b) : Fits b q :=
  ⟨Nat.size_le.mp h.1, Nat.size_le.mp h.2⟩

variable {m n L k : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {s : LLLState m n} {S : Program} {U : Cost}

/-- Public shape and field bounds. Independence handles even zero ambient dimension. -/
structure Input (B : Basis m n) (t : Fin m → ℚ) (L : ℕ) : Prop where
  independent : LinearIndependent ℚ B.col
  rows : m ≤ L
  cols : n ≤ L
  entries : m * n + m ≤ L
  matrix : ∀ r j, Fits L (B r j)
  target : ∀ r, Fits L (t r)

theorem input (hB : LinearIndependent ℚ B.col) (t : Fin m → ℚ) :
    Input B t (cvpBits B t).length := by
  obtain ⟨hm, hn⟩ := Wire.cvpBits_dimensions_le_of_independent B t hB
  have hw := Wire.cvpBits_bounds B t
  exact ⟨hB, hm, hn, hw.entryCount, fun i j => fits_of_size (hw.matrix i j),
    fun i => fits_of_size (hw.target i)⟩

theorem Input.scale (h : Input B t L) : FlagBound.scale m n L ≤ base L := by
  have := h.rows
  have := h.cols
  unfold FlagBound.scale base
  omega

theorem Input.power (h : Input B t L) {d : ℕ} (hd : d ≤ 41) :
    FlagBound.scale m n L ^ d ≤ W L :=
  (Nat.pow_le_pow_left h.scale d).trans (pow_le_W L hd)

/-- The actual pivot transcript passes the first-column comparison,
regardless of every proposed answer and of the lengths of the tapes. -/
theorem accepted (hB : LinearIndependent ℚ B.col) (x : Greedy.Tapes n) :
    FlagBound.Accepted B (Greedy.changes B x) := by
  intro i
  obtain ⟨safe, le⟩ := Greedy.winner_safe B x i hB
  refine ⟨Greedy.winner B x i, rfl, safe.ne, ?_⟩
  rw [← Greedy.query_eq_queryAt, ← Greedy.replay_eq_run]
  exact le

theorem swaps_zero (B : Basis m n) (x : Greedy.Tapes n) (k : ℕ) :
    (Greedy.replay B x k).swaps = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Greedy.replay]
    split <;> exact ih

/-- The entire state at a cut. The smaller wire estimate is used when
substituting into the movement and grid polynomials. -/
structure StateBounds (B : Basis m n) (s : LLLState m n) (L k : ℕ) : Prop where
  stage : FlagBound.StageBounds B L k s
  swaps : s.swaps = 0
  basis : ∀ r j, Fits (W L) (s.basis r j)
  change : ∀ r j, 2 * (s.change r j).natAbs.size + 2 ≤ W L
  basisLength : (svpBits s.basis).length ≤ W L
  changeLength : (CVPBase.Encoding.encode (rows s.change)).length ≤ W L
  wire : (svpBits s.basis).length ≤ basisWire L
  gs : ∀ j, (∀ r, Fits (W L) (RationalChart.Exact.gs s.basis j r)) ∧
    Fits (W L) (Projector.squares s.basis j)

theorem StateBounds.changeSize (h : StateBounds B s L k) (r j : Fin n) :
    (s.change r j).natAbs.size ≤ W L := by
  have := h.change r j
  omega

theorem Input.state (h : Input B t L) (x : Greedy.Tapes n) (k : ℕ) :
    StateBounds B (Greedy.replay B x k) L k := by
  have st : FlagBound.StageBounds B L k (Greedy.replay B x k) := by
    rw [Greedy.replay_eq_run]
    exact (accepted h.independent x).stage h.independent h.matrix k
  have cubic := h.power (d := 3) (by decide)
  have sixth := h.power (d := 6) (by decide)
  have wire := st.basisLength.trans (Nat.pow_le_pow_left h.scale 5)
  exact ⟨st, swaps_zero B x k, fun r j => (st.basis r j).mono cubic,
    fun r j => (st.change r j).trans cubic, wire.trans (basisWire_le L),
    st.changeLength.trans (h.power (by decide)), wire,
    fun j => ⟨fun r => ((st.gs j).1 r).mono sixth, (st.gs j).2.mono sixth⟩⟩

/-- Direct support interface for a cut, without needing a completed execution. -/
theorem prefix_state (hB : LinearIndependent ℚ B.col) (t : Fin m → ℚ)
    (hk : k ≤ n) (hs : s ∈ (Greedy.prefixLaw B (Driver.rounds n) S U k).support) :
    StateBounds B s (cvpBits B t).length k := by
  rw [Greedy.prefixLaw_eq_map B _ S U hk, PMF.mem_support_map_iff] at hs
  obtain ⟨x, _, rfl⟩ := hs
  exact (input hB t).state x k

#print axioms base
#print axioms basisWire
#print axioms W
#print axioms W_def
#print axioms W_eq
#print axioms W_polynomial
#print axioms W_rate
#print axioms base_pos
#print axioms le_base
#print axioms base_pow
#print axioms power_le_W
#print axioms pow_le_W
#print axioms base_le_W
#print axioms length_le_W
#print axioms basisWire_le
#print axioms fits_of_size
#print axioms input
#print axioms Input.scale
#print axioms Input.power
#print axioms accepted
#print axioms swaps_zero
#print axioms StateBounds.changeSize
#print axioms Input.state
#print axioms prefix_state

end CVPRelease.InputBounds
