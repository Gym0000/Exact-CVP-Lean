module

public import CVP.TableGuarantee
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correction with a one-fifth relative net

The net and the tolerance use squared radii. The stopping proof repeatedly
approximates the remaining lattice displacement and sends its norm to zero.
In particular it needs no search for a shortest violating vector.
-/

@[expose] public section
namespace CVP.RelativeNet
open MoveGeometry
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] {L Z : Set E} {x y v v' : E} {R Δ : ℝ}

/-- A single move approximates each sufficiently short lattice displacement. -/
def Net (L Z : Set E) (R : ℝ) : Prop :=
  ∀ v ∈ L, ‖v‖^2 ≤ R → ∃ a ∈ Z, ‖v-a‖ ≤ ‖v‖/5

theorem Net.extend {Z' : Set E} (h : Net L Z R) (sub : Z ⊆ Z') : Net L Z' R := by
  intro v hv hs
  obtain ⟨a, ha, close⟩ := h v hv hs
  exact ⟨a, sub ha, close⟩

variable [InnerProductSpace ℝ E]

theorem inner_upper (hc : Cell L (3/2) x) (hv : v ∈ L) :
    ‖x + (2:ℝ) • v‖^2 - ‖x‖^2 ≤ 7 * ‖v‖^2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hc v hv]

theorem seven (hc : Cell L (3/2) x) (hv : v ∈ L) (hn : -v ∈ L) :
    ‖v‖^2 ≤ ‖x + (2:ℝ) • v‖^2 - ‖x‖^2 ∧
    ‖x + (2:ℝ) • v‖^2 - ‖x‖^2 ≤ 7 * ‖v‖^2 :=
  ⟨inner_margin hc hn, inner_upper hc hv⟩

/-- The minimizer can be tied. Only its objective value is used. -/
theorem contraction (hc : Cell L (3/2) x) (hn : -v' ∈ L)
    {a : E} (hd : v-a ∈ L) (close : ‖v-a‖ ≤ ‖v‖/5)
    (best : ‖x + (2:ℝ) • v'‖^2 ≤ ‖x + (2:ℝ) • v - (2:ℝ) • a‖^2) :
    ‖v'‖^2 ≤ 7/25 * ‖v‖^2 := by
  rw [add_sub_assoc, ← smul_sub] at best
  have upper := inner_upper hc hd
  linarith only [upper, inner_margin hc hn, best, pow_le_pow_left₀ (norm_nonneg _) close 2]

private theorem stop_bound (net : Net L Z R)
    (sub : ∀ v ∈ L, ∀ a ∈ Z, v-a ∈ L)
    (stop : ∀ a ∈ Z, ‖y‖^2 ≤ ‖y - (2:ℝ) • a‖^2) (i : ℕ)
    (hv : v ∈ L) (hs : ‖v‖^2 ≤ R) :
    2 * ⟪y,v⟫_ℝ ≤ 3 * ‖v‖^2 + (1/5:ℝ)^i * (2 * ‖y‖) * ‖v‖ := by
  induction i generalizing v with
  | zero =>
    rw [pow_zero]
    linarith only [real_inner_le_norm y v, sq_nonneg ‖v‖]
  | succ i ih =>
    obtain ⟨a,ha,close⟩ := net v hv hs
    have e := pow_le_pow_left₀ (norm_nonneg _) close 2
    have short : ‖v-a‖^2 ≤ R := by linarith only [hs,e,sq_nonneg ‖v‖]
    have rest := ih (sub v hv a ha) short
    rw [inner_sub_right] at rest
    have h := stop a ha
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    have norm : ‖a‖ ≤ (6/5:ℝ)*‖v‖ := by
      have ht := norm_sub_le v (v-a)
      rw [sub_sub_cancel] at ht
      linarith only [ht,close]
    have err := mul_le_mul_of_nonneg_left close
      (by positivity : 0 ≤ (1/5:ℝ)^i * (2 * ‖y‖))
    rw [pow_succ (1/5:ℝ) i]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) norm 2,e,h,rest,err]

/-- Every stopped near-minimum lies in the outer cell, even if it
was not a hit. The threshold Δ ≤ 2R is inclusive. -/
theorem stopped_cell (net : Net L Z R)
    (sub : ∀ v ∈ L, ∀ a ∈ Z, v-a ∈ L)
    (stop : ∀ a ∈ Z, ‖y‖^2 ≤ ‖y - (2:ℝ) • a‖^2)
    (near : ∀ v ∈ L, ‖y‖^2 ≤ ‖y-v‖^2 + Δ) (hd : Δ ≤ 2*R) :
    Cell L 3 y := by
  intro v hv
  by_cases small : ‖v‖^2 ≤ R
  · have t := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num)
    have out := le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_const_nhds.add ((t.mul_const (2 * ‖y‖)).mul_const ‖v‖))
      (fun i => stop_bound net sub stop i hv small)
    simpa using out
  · have h := near v hv
    rw [norm_sub_sq_real] at h
    linarith only [h,hd,not_le.mp small]

section Coefficients
open CVPBase.Distance FixedMoves NearTable CVP.Candidates

variable {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ}
    {us roots : List (Fin n → ℤ)} {c a : Fin n → ℤ} {δ : ℚ} {J : ℕ}

theorem sub_move (B : Matrix (Fin m) (Fin n) ℚ) (us : List (Fin n → ℤ)) :
    ∀ v ∈ lattice B, ∀ z ∈ vectors B us, v-z ∈ lattice B := by
  rintro _ ⟨u,rfl⟩ _ ⟨z,_,rfl⟩
  exact ⟨u-z, point_sub B u z⟩

/-- Use any successful output of the actual capped correction. -/
theorem corrected_outer (net : Net (lattice B) (vectors B us) R)
    {cap : ℕ} (run : (correct B t us cap c).1 = some a)
    (near : Near B t δ a) (hd : (δ:ℝ) ≤ 2*R) :
    Cell (lattice B) 3 (residual B t a) := by
  obtain ⟨j, _, _, ⟨_, h⟩ | ⟨_, hfixed, h⟩⟩ := correct_spec B t us c cap
  · rw [h] at run
    contradiction
  · rw [h] at run
    obtain rfl := Option.some.inj run
    have hb := best_vector B t us (walk B t us c j)
    rw [hfixed] at hb
    exact stopped_cell net (sub_move B us) hb near.geometric hd

/-- Every iterate, including after an early stop, remains in the same
parity class with a geometrically shrinking displacement. -/
theorem walk_contraction (hcov : Net (lattice B) (vectors B us) R)
    (hcell : Cell (lattice B) (3/2) (residual B t a))
    {v : Ambient m} (hv : v ∈ lattice B)
    (hstart : residual B t c = residual B t a + (2 : ℝ) • v) (hsmall : ‖v‖^2 ≤ R)
    (k : ℕ) :
    ∃ v' ∈ lattice B,
      residual B t (walk B t us c k) = residual B t a + (2 : ℝ) • v' ∧
      ‖v'‖^2 ≤ (7/25 : ℝ)^k * ‖v‖^2 := by
  induction k with
  | zero => exact ⟨v, hv, hstart, by simp⟩
  | succ k ih =>
    obtain ⟨_, ⟨u, rfl⟩, he, hd⟩ := ih
    let b := walk B t us c k
    let z := chosen B t us b
    have hw : ‖point B u‖ ^ 2 ≤ R :=
      hd.trans ((mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀
        (by norm_num : (0:ℝ) ≤ 7/25) (by norm_num))).trans hsmall)
    have stepEq : residual B t (advance B t us b) =
        residual B t a + (2 : ℝ) • point B (u - z) := by
      change residual B t (move b z) = _
      rw [residual_move, show residual B t b = _ from he, point_sub, smul_sub, add_sub_assoc]
    rw [walk_succ]
    refine ⟨_, ⟨u - z, rfl⟩, stepEq, ?_⟩
    have hm := best_vector B t us b
    rw [stepEq, show residual B t b = _ from he] at hm
    have hneg : -point B (u-z) ∈ lattice B := ⟨-(u-z), point_neg B _⟩
    obtain ⟨v,hv,close⟩ := hcov (point B u) ⟨u,rfl⟩ hw
    have step := contraction hcell hneg (sub_move B us _ ⟨u,rfl⟩ v hv) close (hm v hv)
    rw [pow_succ' (7/25 : ℝ) k, mul_assoc]
    exact step.trans (mul_le_mul_of_nonneg_left hd (by norm_num))

/-- A successful hit is recovered as its original *coefficient vector*.
The hypothesis on the pass count involves only the input and the scale. -/
theorem recover_inner (hB : LinearIndependent ℚ B.col)
    (hcov : Net (lattice B) (vectors B us) R) (hcell : Cell (lattice B) (3/2) (residual B t a))
    {v : Ambient m} (hv : v ∈ lattice B)
    (hstart : residual B t c = residual B t a + (2 : ℝ) • v) (hsmall : ‖v‖^2 ≤ R)
    {k : ℕ} (hcap : (7/25 : ℝ)^k * R < 1 / (denominator B 0 : ℝ)^2) :
    (correct B t us (k+1) c).1 = some a := by
  obtain ⟨w, hw, he, hd⟩ := walk_contraction hcov hcell hv hstart hsmall k
  have zero : w = 0 := by
    by_contra hn
    exact (not_lt_of_ge (lattice_gap B hw hn)) <|
      (hd.trans (mul_le_mul_of_nonneg_left hsmall (by positivity))).trans_lt hcap
  rw [zero, smul_zero, add_zero] at he
  have hit := residual_injective B t hB he
  rw [correct_last, hit, ite_eq_left ((stationary_iff ..).mp (inner_stationary us hcell))]

/-- For each required record there is a root in its parity class
whose squared displacement is small enough for the first correction. -/
def RootHits (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ)
    (roots : List (Fin n → ℤ)) (R : ℝ) (δ : ℚ) : Prop :=
  ∀ a, Near B t δ a → Cell (lattice B) (3/2) (residual B t a) →
    ∃ u, a + 2 • u ∈ roots ∧ ‖point B u‖^2 ≤ R

theorem inner_kept (hB : LinearIndependent ℚ B.col)
    (hc : Net (lattice B) (vectors B us) R) (hits : RootHits B t roots R δ)
    (hcap : (7/25 : ℝ)^J * R < 1 / (denominator B 0 : ℝ)^2)
    (hn : Near B t δ a) (hcell : Cell (lattice B) (3/2) (residual B t a)) :
    a ∈ representatives B t (survivors B t us roots (J+1)) := by
  obtain ⟨u, hm, hsmall⟩ := hits a hn hcell
  have start : residual B t (a + 2 • u) = residual B t a + (2 : ℝ) • point B u := by
    have eq : a + 2 • u = move a (-u) := by
      funext i
      simp [move, two_mul]
      omega
    rw [eq, residual_move, point_neg, smul_neg, sub_neg_eq_add]
  have ha : a ∈ survivors B t us roots (J+1) :=
    List.mem_filterMap.mpr ⟨_, hm, recover_inner hB hc hcell ⟨u, rfl⟩ start hsmall hcap⟩
  obtain ⟨b, hb, hp, le⟩ := represented B t ha
  exact inner_unique hB hcell hp le ▸ hb

/-- Both inclusions and one representative per parity class for the relative net. -/
theorem sandwich (hB : LinearIndependent ℚ B.col) (hc : Net (lattice B) (vectors B us) R)
    (hits : RootHits B t roots R δ) (hδ : 0 ≤ δ) (htol : (δ : ℝ) ≤ 2*R)
    (hcap : (7/25 : ℝ)^J * R < 1 / (denominator B 0 : ℝ)^2) :
    let S := output B t us roots (J+1) δ
    (S.map parity).Nodup ∧ (∃ a ∈ S, Closest B t a) ∧
    (∀ a, Near B t δ a → Cell (lattice B) (3/2) (residual B t a) → a ∈ S) ∧
    (∀ a ∈ S, Near B t δ a ∧ Cell (lattice B) 3 (residual B t a)) := by
  let xs := survivors B t us roots (J+1)
  let ys := representatives B t xs
  obtain ⟨z, hz⟩ := exists_closest B t
  have hn : Near B t δ z := fun w => (hz w).trans (le_add_of_nonneg_right hδ)
  have hz' : z ∈ ys := inner_kept hB hc hits hcap hn (closest_inner hz)
  have eq (a) : a ∈ trim B t δ ys ↔ a ∈ ys ∧ Near B t δ a :=
    mem_trim B t ⟨z, hz', hz⟩
  have sub : (trim B t δ ys).Sublist ys := by
    cases ys with
    | nil => exact List.Sublist.refl _
    | cons b rest => exact List.filter_sublist
  refine ⟨(distinct B t xs).sublist (sub.map parity), ⟨z, (eq z).mpr ⟨hz', hn⟩, hz⟩,
    fun a ha hi => (eq a).mpr ⟨inner_kept hB hc hits hcap ha hi, ha⟩, ?_⟩
  intro a ha
  obtain ⟨hrep, hnear⟩ := (eq a).mp ha
  have hs : a ∈ xs := representatives_subset B t hrep
  obtain ⟨c, _, hok⟩ := List.mem_filterMap.mp hs
  exact ⟨hnear, corrected_outer hc hok hnear htol⟩

/-- The cold zero-tolerance specialization recovers exactly all minimizers. -/
theorem exact_cold (hB : LinearIndependent ℚ B.col) (hc : Net (lattice B) (vectors B us) R)
    (hits : RootHits B t roots R 0) (hr : 0 ≤ R)
    (hcap : (7/25 : ℝ)^J * R < 1 / (denominator B 0 : ℝ)^2) (a : Fin n → ℤ) :
    a ∈ output B t us roots (J+1) 0 ↔ Closest B t a := by
  obtain ⟨_, _, lo, hi⟩ := sandwich hB hc hits le_rfl (by push_cast; linarith) hcap
  constructor
  · intro ha z
    simpa using (hi a ha).1 z
  · intro h
    exact lo a (fun z => by simpa using h z) (closest_inner h)

/-- Section 6 at the actual two energy thresholds. The table covers
energy 8d, whereas a hit needs energy only 19d/3. The denominator of the
input supplies the positive lower bound on every nonzero lattice length. -/
theorem v03_sandwich (hB : LinearIndependent ℚ B.col)
    {s d κ : ℝ} (hs : 0 < s) (hd : 0 ≤ d) (hκ : 1 ≤ κ)
    (net : ∀ v ∈ lattice B, κ * ‖v‖^2 / s^2 ≤ 8*d →
      ∃ u ∈ 0 :: us, ‖v - point B u‖ ≤ ‖v‖/5)
    (hits : ∀ a, Near B t δ a → Cell (lattice B) (3/2) (residual B t a) →
      ∃ u, a + 2 • u ∈ roots ∧ κ * ‖point B u‖^2 / s^2 ≤ 19*d/3)
    (hδ : 0 ≤ δ) (htol : κ * (δ : ℝ) / s^2 ≤ d)
    (hcap : (7/25 : ℝ)^J * (8*d*s^2) < 1 / (denominator B 0 : ℝ)^2) :
    let S := output B t us roots (J+1) δ
    (S.map parity).Nodup ∧ (∃ a ∈ S, Closest B t a) ∧
    (∀ a, Near B t δ a → Cell (lattice B) (3/2) (residual B t a) → a ∈ S) ∧
    (∀ a ∈ S, Near B t δ a ∧ Cell (lattice B) 3 (residual B t a)) := by
  have kp := zero_lt_one.trans_le hκ
  have radius (b : ℝ) : κ * b / s^2 ≤ 8*d ↔ b ≤ 8*d*s^2/κ := by
    rw [div_le_iff₀ (sq_pos_of_pos hs), le_div_iff₀ kp, mul_comm κ]
  refine sandwich (R := 8*d*s^2/κ) hB ?_ ?_ hδ ?_ ?_
  · intro v hv short
    obtain ⟨u, hu, close⟩ := net v hv ((radius _).mpr short)
    exact ⟨point B u, ⟨u,hu,rfl⟩, close⟩
  · intro a hn hi
    obtain ⟨u, hu, small⟩ := hits a hn hi
    exact ⟨u, hu, (radius _).mp (by linarith only [small,hd])⟩
  · have h := (radius _).mp (htol.trans (show d ≤ 8*d by linarith))
    linarith [show (0:ℝ) ≤ 8*d*s^2/κ by positivity]
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (div_le_self (by positivity) hκ) (by positivity)) hcap

end Coefficients
end CVP.RelativeNet
