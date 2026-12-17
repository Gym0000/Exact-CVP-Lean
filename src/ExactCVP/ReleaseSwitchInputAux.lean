import ExactCVP.ReleaseSwitchInputBasic

/-!
# Shared addresses and the auxiliary switch

The weight and variance arrays precede the chart cursor in both modes.
Publishing an auxiliary job replaces the row port by the destination
of the rational copy and advances the free pointer past eight saved words.
-/

namespace CVPRelease.SwitchInput

open ForestArgs (Args)
open LayerTables (Context plan ports)
open TreeTailRate (PortBits)

variable {x : Args} {m n k G N b len pc : ℕ} {p : PickScan.Fraction}

/-- The layout equations are independent of a reader witness. In particular
the records and the cumulative sums may both have length zero. -/
theorem layer_offsets (h : Context x p G N m k) :
    let a := plan x p G N m k h
    let u := ports x p G N m k h
    let l := 15*x.d+x.tail
    u.table + N*(l-k) + 4*N = u.sums ∧ u.sums + N = u.rows ∧
      u.rows = a.F ∧ u.qs = u.rows + k*l + k + k ∧ u.qs + 2*k = a.next := by
  obtain ⟨_, _, sums, records⟩ := WeightFrame.capacity x.f m (15*x.d+x.tail) k N
  exact ⟨records, sums, rfl, rfl, rfl⟩

theorem layer_ports (h : Context x p G N m k) (cap : (plan x p G N m k h).next.size ≤ b) :
    PortBits (ports x p G N m k h) b := by
  let u := ports x p G N m k h
  let a := plan x p G N m k h
  obtain ⟨table, sums, rows, _, pairs⟩ := layer_offsets h
  have hr : u.rows ≤ a.next := rows.le.trans a.front_le
  have hs : u.sums ≤ a.next := (Nat.le_add_right ..).trans (sums.le.trans hr)
  have ht : u.table ≤ a.next :=
    (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (table.le.trans hs))
  have hq : u.qs ≤ a.next := (Nat.le_add_right ..).trans pairs.le
  exact ⟨(Nat.size_le_size hs).trans cap, (Nat.size_le_size ht).trans cap,
    (Nat.size_le_size hr).trans cap, (Nat.size_le_size hq).trans cap⟩

variable {j : AuxEntry.Job m n} {ok : AuxEntry.Valid j}

/-- The auxiliary port for rows skips the square matrix and target.
The pair port still addresses the old chart. -/
theorem auxiliary_offsets (ok : AuxEntry.Valid j) :
    let a := AuxEntry.plan ok
    let u := AuxSeal.ports ok
    let N := j.rows.length
    u.table + N*(j.rank-j.cur.cut) + 4*N = u.sums ∧ u.sums + N = a.F ∧
      u.qs + 2*j.cur.cut = a.next ∧
      u.rows = a.next + j.rank*j.rank + j.rank ∧
      u.rows + j.cur.cut*(2+2*j.rank) = AuxSeal.next ok ∧
      (AuxSeal.args ok).f = AuxSeal.next ok + 8 := by
  obtain ⟨table, sums, rows, _, pairs⟩ := layer_offsets ok.context
  exact ⟨table, sums.trans rows, pairs, rfl, rfl, rfl⟩

theorem auxiliary_pointer (h : AuxScalar.Bounds ok pc b) :
    (AuxSeal.args ok).f.size ≤ width b :=
  (AuxRate.base_bits (l := j.rank) h.fields.shape.dim h.fields.shape.cut h.before).trans
    ((show 4*b+10 ≤ 4*b+13 by omega).trans (linear_le b))

theorem auxiliary_ports (h : AuxScalar.Bounds ok pc b) :
    PortBits (AuxSeal.ports ok) (width b) := by
  have shared := layer_ports ok.context (h.before.trans (le_width b))
  obtain ⟨_, _, _, _, last, saved⟩ := auxiliary_offsets ok
  have row : (AuxSeal.ports ok).rows ≤ (AuxSeal.args ok).f :=
    (Nat.le_add_right ..).trans (last.le.trans ((Nat.le_add_right ..).trans saved.symm.le))
  exact ⟨shared.sums, shared.table, (Nat.size_le_size row).trans (auxiliary_pointer h), shared.qs⟩

/-- Move from the prefix's cut to the cut recomputed on the projected basis. -/
theorem auxiliary_children (h : AuxScalar.Bounds ok pc b) :
    (AuxSeal.child ok).length.size ≤ b ∧
      ∀ v ∈ AuxSeal.child ok, ∀ i, ScalarBounds.signedBits (v i) ≤ b+1 := by
  rw [AuxSeal.child_eq]
  exact reindex_bounds _ h.fields.count h.fields.children

theorem auxiliary_pc (h : AuxScalar.Bounds ok pc b) : (pc+1353).size ≤ b+13 := by
  rw [show pc+1353 = pc+1082+271 from rfl]
  exact AuxRate.offset h.code (by decide)

/-- The numerical premises for the first summand of the live `AuxWalk.price`.
All child and pointer estimates follow from the entry bounds. -/
theorem auxiliary (h : AuxScalar.Bounds ok pc b) (host : len.size ≤ b) :
    Inputs (AuxSeal.args ok) j.basis j.point j.cur.variance (AuxSeal.child ok)
      (AuxSeal.ports ok) len (pc+1353) (width b) := by
  obtain ⟨count, signed⟩ := auxiliary_children h
  exact of_layer (x := j.args) (A := j.basis) (xs := AuxSeal.child ok) h.fields.shape
    ok.step.1.symm (auxiliary_pointer h) (auxiliary_ports h) host (auxiliary_pc h)
    count signed h.wire h.variance

#print axioms layer_offsets
#print axioms layer_ports
#print axioms auxiliary_offsets
#print axioms auxiliary_pointer
#print axioms auxiliary_ports
#print axioms auxiliary_children
#print axioms auxiliary_pc
#print axioms auxiliary

end CVPRelease.SwitchInput
