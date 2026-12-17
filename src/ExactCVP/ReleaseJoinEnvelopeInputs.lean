import ExactCVP.ReleaseGroupGate
import ExactCVP.ReleaseOnlineKeys
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseInputBounds

/-!
# Signed inputs and allocation for the physical join

The caller specifies bounds on the mathematical entries, including duplicates.
A zero dimension leaves the corresponding flat region empty. There are no
bounds on stale memory, the output stream or temporary registers.
-/

namespace CVPRelease.JoinEnvelope

open LinftySVP.Algorithm (Memory Program State)
open GroupGate (Data Input Outcome)
open Edge (RowAt TableAt Fits FitsTable RegionFits)

variable {m n w p d r : ℕ} {D : Data m n} {s : Memory}

/-- Pointwise input contract on the original lists, shift, matrix and two targets. -/
abbrev Incoming (D : Data m n) (w : ℕ) :=
  GroupBuild.Bounds w D.C D.xs.get D.ys.get D.shift

theorem incoming_of_entries
    (xs : ∀ x ∈ D.xs, ∀ j, (x j).natAbs.size ≤ w)
    (ys : ∀ y ∈ D.ys, ∀ j, (y j).natAbs.size ≤ w)
    (shift : ∀ j, (D.shift j).natAbs.size ≤ w)
    (matrix : ∀ i j, (D.C.matrix i j).natAbs.size ≤ w)
    (first : ∀ i, (D.C.first i).natAbs.size ≤ w)
    (second : ∀ i, (D.C.second i).natAbs.size ≤ w) : Incoming D w :=
  ⟨⟨fun i => xs _ (List.get_mem _ i), shift, matrix, first⟩,
    fun i => ys _ (List.get_mem _ i), second⟩

/-- The recursive maximum is the least bound on the flat region. -/
theorem regionWidth_le : GroupBuild.regionWidth s p d ≤ w ↔ RegionFits s p d w := by
  constructor
  · intro le i hi
    exact (GroupBuild.region_fits s p d i hi).trans le
  · induction d with
    | zero => intro _; exact Nat.zero_le _
    | succ d ih =>
      intro h
      rw [GroupBuild.regionWidth, GroupSlice.magnitudeBits_eq]
      exact max_le (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h d (Nat.lt_succ_self d))

theorem row_width {x : Fin d → ℤ} (atRow : RowAt s p x) (bound : Fits w x) :
    GroupBuild.regionWidth s p d ≤ w := by
  apply regionWidth_le.mpr
  intro i hi
  rw [show s (p+i) = x ⟨i,hi⟩ from atRow ⟨i,hi⟩]
  exact bound _

theorem table_width {X : Split.IntTable r d} (atTable : TableAt s p X)
    (bound : FitsTable w X) : GroupBuild.regionWidth s p (r*d) ≤ w :=
  row_width (Edge.tableAt_iff_flat.mp atTable) (fun k => bound k.divNat k.modNat)

/-- The two price parameters are controlled even when the six inputs alias. -/
theorem widths (h : Input D s) (e : Incoming D w) :
    GroupBuild.signedWidth s (D.sources 0) D.u D.v m n ≤ w ∧
    ParityRows.magnitudeWidth D.xs.get ≤ w := by
  have t := h.resident
  exact ⟨max_le (max_le (table_width t.matrix e.matrix) (row_width t.shift e.shift))
    (max_le (max_le (row_width t.first e.first) (row_width t.second e.second))
      (max_le (table_width t.rows e.rows) (table_width t.other e.other))),
    ParityRows.magnitudeWidth_le.mpr e.rows⟩

theorem width_iff (h : Input D s) : D.width s ≤ w ↔ Incoming D w := by
  refine ⟨fun le => ?_, fun e => (widths h e).1⟩
  have b := h.resident.bounds
  exact ⟨⟨fun i j => (b.rows i j).trans le, fun j => (b.shift j).trans le,
    fun i j => (b.matrix i j).trans le, fun i => (b.first i).trans le⟩,
    fun i j => (b.other i j).trans le, fun i => (b.second i).trans le⟩

/-- Extra words per unit of quota, list length or constant overhead. -/
def reserve (m n : ℕ) := 2*n + 2*m + 9

theorem allocation (u v Q m n : ℕ) :
    BucketDraw.len u n + u*n + 8*u + 1 + 2*Q + GroupBuild.space Q v m n ≤
      (Q + u + v + 1) * reserve m n := by
  have k : BucketDraw.k u ≤ u := Nat.log_le_self 2 u
  unfold BucketDraw.len GroupBuild.space reserve
  have kn := Nat.mul_le_mul_right n k
  nlinarith only [k, kn, Nat.zero_le (v*n), Nat.zero_le (u*m), Nat.zero_le (v*m),
    Nat.zero_le n, Nat.zero_le m, Nat.zero_le Q, Nat.zero_le v]

theorem past (D : Data m n) (a : D.Draw) : D.p < D.next a :=
  D.past.trans_le ((Nat.le_add_right D.base (2*D.e a)).trans (GroupGate.after_ids D a))

/-- Reserve for any draw, before knowing whether the worker emits or the gate passes. -/
theorem next_le (pos : 0 < D.u) (a : D.Draw) :
    D.next a ≤ D.p + (D.Q + D.u + D.v + 1) * reserve m n := by
  have size : D.e a ≤ D.Q := (BucketJoint.emitted_bound a).trans (min_le_right ..)
  have start : (D.src a).d ≤
      D.p + BucketDraw.len D.u n + D.u*n + 8*D.u + 1 + 2*D.Q :=
    BucketJoint.frontier_bound pos size
  have room : GroupBuild.space (D.e a) D.v m n ≤ GroupBuild.space D.Q D.v m n := by
    unfold GroupBuild.space
    gcongr
  have budget := allocation D.u D.v D.Q m n
  rw [Data.next,Data.plan,GroupBuild.plan_end]
  split <;> omega

theorem nonemission (a : D.Draw) (excess : D.Q < D.K a) : D.next a = D.base := by
  have fail : ¬D.Pass a := mt (D.fits a) (not_le.mpr excess)
  have empty : D.e a = 0 := ite_eq_right (not_le.mpr excess)
  rw [Data.next, ite_eq_right fail]
  change D.base + 2*D.e a = D.base
  rw [empty, Nat.mul_zero, Nat.add_zero]

variable {P : Program} {t z : State} {a : D.Draw} {k : ℕ}

/-- A caller can reuse the whole suffix starting at the actual first free word.
Only the implication concerning zeros needs a clean tail on entry. -/
theorem returned (h : Input D t.mem) (o : Outcome D P t a z k) :
    (∀ j, 256 < j → j < D.p → z.mem j = t.mem j) ∧
    (∀ j ≥ D.next a, z.mem j = t.mem j) ∧
    (Guest.Clean D.p t.mem → Guest.Clean (D.next a) z.mem) ∧
    (z.mem 255 = 0 → z.mem 249 = (D.next a : ℤ)) := by
  have above := (o.space h.layout.pos).2.2
  refine ⟨fun j hi lt => o.frame.high j hi (.inl lt), above,
    fun clean j hj => (above j hj).trans (clean j ((past D a).le.trans hj)), ?_⟩
  intro ok
  have pass := o.output.decision.1.mp ok
  rw [Data.next, ite_eq_left pass]
  exact (o.output.built pass).next

end CVPRelease.JoinEnvelope
