import ExactCVP.ReleaseSVPBoostBounds

/-!
# Fresh trials and the exact tape law

The distribution includes every failed sample and has product atoms in
chronological order. The same distribution is obtained by decoding the
terminal states of independent standalone guest executions.
-/

noncomputable section
namespace CVPRelease.SVPBoost

open Spec (Basis Coeff Shortest svpBits Stores answer)
open LinftySVP.Algorithm (State Program execute bits)
open GDD.Prob (iidList iidList_succ iidList_apply)
open scoped ENNReal

variable {α β : Type} {m n T k : ℕ} {S : Program} {Q : Basis m n}

abbrev Trial (S : Program) (Q : Basis m n) (T : ℕ) : Prop :=
  Spec.Trial S (svpBits Q) T (fun _ => True)
    (fun u => ∃ z, Stores u (answer z) ∧ Shortest Q z)

theorem iid_map (p : PMF α) (f : α → β) (k : ℕ) :
    (iidList p k).map (List.map f) = iidList (p.map f) k := by
  induction k with
  | zero => simp [PMF.map]
  | succ k ih =>
    rw [iidList_succ, iidList_succ, PMF.map_bind, PMF.bind_map, ← ih]
    simp only [PMF.map_comp, Function.comp_def, List.map_cons]

theorem iid_support (p : PMF α) (xs : List α) :
    xs ∈ (iidList p k).support ↔ xs.length = k ∧ ∀ x ∈ xs, x ∈ p.support := by
  induction k generalizing xs with
  | zero => cases xs <;> simp
  | succ k ih =>
    rw [iidList_succ, PMF.mem_support_bind_iff]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨ys, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp h
      obtain ⟨len, each⟩ := (ih ys).mp hy
      exact ⟨congrArg Nat.succ len, List.forall_mem_cons.mpr ⟨hx, each⟩⟩
    · cases xs with
      | nil => simp
      | cons x ys =>
        rintro ⟨len, h⟩
        obtain ⟨hx, each⟩ := List.forall_mem_cons.mp h
        exact ⟨x, hx, (PMF.mem_support_map_iff ..).mpr
          ⟨ys, (ih ys).mpr ⟨Nat.succ.inj len, each⟩, rfl⟩⟩

/-- An exact product event without an assumption of finite ambient type. -/
theorem iid_all (p : PMF α) (E : Set α) (k : ℕ) :
    (iidList p k).toOuterMeasure {xs | ∀ x ∈ xs, x ∈ E} = (p.toOuterMeasure E) ^ k := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iidList_succ, PMF.toOuterMeasure_bind_apply, pow_succ', ← ih]
    conv => rhs; lhs; rw [PMF.toOuterMeasure_apply]
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [PMF.toOuterMeasure_map_apply]
    by_cases hx : x ∈ E
    · simp [Set.preimage, hx]
    · simp [Set.preimage, hx]

theorem partition (p : PMF α) (E : Set α) :
    p.toOuterMeasure E + p.toOuterMeasure Eᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_add, ← p.tsum_coe]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ E <;> simp [hx]

theorem success_of_error (p : PMF α) (E : Set α) {e : ℝ≥0∞}
    (h : p.toOuterMeasure Eᶜ ≤ e) : 1 - e ≤ p.toOuterMeasure E :=
  tsub_le_iff_right.mpr ((partition p E).symm.le.trans (add_le_add le_rfl h))

/-- The chronological joint law of the actual optional replies. -/
def tapes (S : Program) (Q : Basis m n) (T k : ℕ) : PMF (Tape n) :=
  iidList (Decode.kernel S (svpBits Q) T n) k

def output (S : Program) (Q : Basis m n) (T k : ℕ) (pos : 0 < n) (tie : Tie n) :
    PMF (Coeff n) := (tapes S Q T k).map (select Q pos tie)

def paths (S : Program) (Q : Basis m n) (T k : ℕ) : PMF (List State) :=
  iidList (execute S (svpBits Q) (T+1)) k

def decoded (Q : Basis m n) (s : State) : Reply n :=
  Decode.reply n (ShortBits.cap (svpBits Q).length) s.mem

theorem tapes_zero : tapes S Q T 0 = PMF.pure [] := by simp [tapes]

theorem tapes_succ :
    tapes S Q T (k+1) = (Decode.kernel S (svpBits Q) T n).bind
      (fun r => (tapes S Q T k).map (List.cons r)) :=
  iidList_succ _ _

theorem tapes_mass (xs : Tape n) :
    tapes S Q T k xs = if xs.length = k then
      (xs.map (Decode.kernel S (svpBits Q) T n)).prod else 0 :=
  iidList_apply _ _ _

theorem tapes_support (xs : Tape n) :
    xs ∈ (tapes S Q T k).support ↔
      xs.length = k ∧ ∀ r ∈ xs, r ∈ (Decode.kernel S (svpBits Q) T n).support :=
  iid_support _ _

theorem paths_map : (paths S Q T k).map (List.map (decoded Q)) = tapes S Q T k :=
  iid_map _ _ _

theorem output_paths (pos : 0 < n) (tie : Tie n) :
    output S Q T k pos tie = (paths S Q T k).map
      (fun ss => select Q pos tie (ss.map (decoded Q))) := by
  rw [output, ← paths_map, PMF.map_comp]
  rfl

/-- An observation of all replies and the winner, with no conditioning. -/
theorem joint (pos : 0 < n) (tie : Tie n) (K : Tape n → Coeff n → PMF α) :
    (paths S Q T k).bind (fun ss =>
      let xs := ss.map (decoded Q)
      K xs (select Q pos tie xs)) =
    (tapes S Q T k).bind (fun xs => K xs (select Q pos tie xs)) := by
  rw [← paths_map, PMF.bind_map]
  rfl

/-- Time and peak of the guest calls on the original executions. -/
structure Costs (S : Program) (Q : Basis m n) (T k : ℕ) (ss : List State) : Prop where
  length : ss.length = k
  each : ∀ s ∈ ss, s ∈ (execute S (svpBits Q) (T+1)).support ∧
    s.halted = true ∧ s.time ≤ T ∧ s.peak ≤ T
  total : (ss.map (fun s => s.time)).sum ≤ k * T
  peak : (ss.map (fun s => s.peak)).foldr max 0 ≤ T

private theorem aggregate {ss : List State}
    (h : ∀ s ∈ ss, s.time ≤ T ∧ s.peak ≤ T) :
    (ss.map (fun s => s.time)).sum ≤ ss.length * T ∧ (ss.map (fun s => s.peak)).foldr max 0 ≤ T := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    obtain ⟨⟨ht, hp⟩, rest⟩ := List.forall_mem_cons.mp h
    obtain ⟨total, peak⟩ := ih rest
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, List.foldr_cons]
    exact ⟨by omega, max_le hp peak⟩

theorem path_costs (sol : Trial S Q T) {ss : List State} (hs : ss ∈ (paths S Q T k).support) :
    Costs S Q T k ss := by
  obtain ⟨len, each⟩ := (iid_support _ _).mp hs
  have h := fun s hs => sol.1 s (each s hs)
  have agg := aggregate (T := T) (ss := ss) fun s hs => ⟨(h s hs).2.1, (h s hs).2.2.1⟩
  rw [len] at agg
  exact ⟨len, fun s hs => ⟨each s hs, (h s hs).1, (h s hs).2.1, (h s hs).2.2.1⟩, agg.1, agg.2⟩

theorem tape_widths (pos : 0 < n) {xs : Tape n} (h : xs ∈ (tapes S Q T k).support)
    {z : Coeff n} (hz : some z ∈ xs) :
    (∑ j, (2 * bits (z j) + 2)) + 1 ≤ (svpBits Q).length ^ 2 := by
  obtain ⟨s, _, eq⟩ := (PMF.mem_support_map_iff ..).mp (((tapes_support xs).mp h).2 _ hz)
  rw [← ShortBits.cap_eq]
  exact Decode.reply_widths pos eq

theorem output_support (pos : 0 < n) (tie : Tie n) (hQ : LinearIndependent ℚ Q.col)
    {z : Coeff n} (hz : z ∈ (output S Q T k pos tie).support) :
    Safe Q pos z ∧ (z = fallback Q pos tie ∨ some z ∈ (Decode.kernel S (svpBits Q) T n).support) := by
  obtain ⟨xs, hx, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  exact ⟨select_safe Q pos tie hQ xs,
    (select_spec Q pos tie xs).source.imp_right (((tapes_support xs).mp hx).2 _)⟩

#print axioms iid_map
#print axioms iid_support
#print axioms partition
#print axioms success_of_error
#print axioms tapes_zero
#print axioms tapes_succ
#print axioms tapes_support
#print axioms output_paths
#print axioms aggregate
#print axioms iid_all
#print axioms tapes_mass
#print axioms paths_map
#print axioms joint
#print axioms path_costs
#print axioms tape_widths
#print axioms output_support

end CVPRelease.SVPBoost
