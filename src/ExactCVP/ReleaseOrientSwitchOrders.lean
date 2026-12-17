import ExactCVP.ReleaseOrientSwitchArithmetic

/-!
# Arithmetic at the two dense order sites

The original cleared target is used once on each side. The first m
words of the clean suffix already encode the other target. Leaving these
words below the allocation frontier makes them available to both orders.
The statements here concern data and quota, before any register adapter.
-/

namespace CVPRelease.OrientSwitch

open LinftySVP.Algorithm (Program State Memory)
open Edge (RowAt TableAt)
open OrientFork (Request Raw)
open GroupGate (Data)

variable {m n : ℕ} {r : Request m n} {s z : State} {body : Slot} {P : Program}

/-- The same cleared matrix and the same bit lift are used in both orders. -/
noncomputable def leftData (r : Request m n) (f : ℕ) : Data m n :=
  ⟨r.c, Twice.prepare r.B r.t r.t 0, r.xs, r.ys, ActualTags.bitLift r.w,
    r.matrix, r.target, r.F, r.x, r.y, r.shift, f⟩

noncomputable def rightData (r : Request m n) (f : ℕ) : Data m n :=
  ⟨r.c, Twice.prepare r.B r.t 0 r.t, r.ys, r.xs, ActualTags.bitLift r.w,
    r.matrix, r.F, r.target, r.y, r.x, r.shift, f⟩

/-- The memory part of GroupGate.Resident with no assumption that
the ports have already been moved into the group ABI. -/
structure Sources (D : Data m n) (u : Memory) : Prop where
  layout : GroupGate.Layout D
  matrix : TableAt u D.matrix D.C.matrix
  first : RowAt u D.first D.C.first
  second : RowAt u D.second D.C.second
  rows : TableAt u D.rows D.xs.get
  other : TableAt u D.other D.ys.get
  shift : RowAt u D.offset D.shift

theorem Sources.input {D : Data m n} {u : Memory} (a : Sources D u)
    (ports : GroupGate.Ports D u) (worker : BucketDraw.Entry u D.u n D.Q D.rows D.p) :
    GroupGate.Input D u :=
  ⟨a.layout, ⟨ports, a.matrix, a.first, a.second, a.rows, a.other, a.shift⟩, worker⟩

theorem DenseEntry.positive (d : DenseEntry r body P s z) :
    0 < r.u ∧ 0 < r.v ∧ 0 < z.mem 27 ∧ 2^n < r.count * 2^CVP.Parameters.hot r.c n := by
  have large := d.large
  have pos : 0 < r.u*r.v := lt_of_le_of_lt (Nat.zero_le _) large
  have nz := Nat.mul_ne_zero_iff.mp (ne_of_gt pos)
  refine ⟨Nat.pos_of_ne_zero nz.1, Nat.pos_of_ne_zero nz.2, ?_,
    lt_of_not_ge (mt r.scaled.mpr (not_le.mpr large))⟩
  rw [d.excess]
  omega

theorem DenseEntry.orders_ready (d : DenseEntry r body P s z) (f : ℕ) (free : r.F+m ≤ f) :
    Sources (leftData r f) z.mem ∧ Sources (rightData r f) z.mem ∧
    z.mem 212 = ((leftData r f).Q : ℤ) ∧ z.mem 212 = ((rightData r f).Q : ℤ) ∧
    Guest.Clean f z.mem := by
  have a := d.raw
  have l := a.layout
  have high := d.high.free a
  have extend {p len : ℕ} (b : OrientFork.Below r.F p len) : GroupBuild.Below f p len :=
    ⟨by have := b.high; omega, b.last.trans (by omega)⟩
  have zero : GroupBuild.Below f r.F m := ⟨by omega, free⟩
  have row : RowAt z.mem r.F (0 : Spec.Coeff m) := fun _ => d.clean _ (Nat.le_add_right ..)
  have left : GroupGate.Layout (leftData r f) :=
    ⟨d.positive.1, l.left.high, extend l.left, extend l.matrix, extend l.target,
      zero, extend l.right, extend l.shift⟩
  have right : GroupGate.Layout (rightData r f) :=
    ⟨d.positive.2.1, l.right.high, extend l.right, extend l.matrix, zero,
      extend l.target, extend l.left, extend l.shift⟩
  refine ⟨⟨left, ?_, ?_, ?_, a.left, a.right, a.shift⟩,
    ⟨right, ?_, ?_, ?_, a.right, a.left, a.shift⟩, d.quota, d.quota,
    fun i hi => d.clean _ (by omega)⟩
  · simp only [leftData, Twice.prepare, Twice.inputDen_eq]; exact a.matrix
  · simp only [leftData, Twice.prepare, Twice.inputDen_eq]; exact a.target
  · intro i
    simpa [leftData, Twice.prepare, CVPBase.Distance.clear] using row i
  · simp only [rightData, Twice.prepare, Twice.inputDen_eq]; exact a.matrix
  · intro i
    simpa [rightData, Twice.prepare, CVPBase.Distance.clear] using row i
  · simp only [rightData, Twice.prepare, Twice.inputDen_eq]; exact a.target

/-- The two GroupEngine laws may have different allocation pointers,
but the list orders, target positions, shift and solver agree exactly
with the single chronological law used in the slot contract. -/
theorem orders_eq (r : Request m n) (f g : ℕ) (Z : Program) (T : ℕ → ℕ) :
    let l := leftData r f
    let d := rightData r g
    r.orders Z T =
      (DenseCoeff.law l.c r.B r.t r.t 0 l.shift l.xs l.ys Z T).bind fun a =>
        (DenseCoeff.law d.c r.B r.t 0 r.t d.shift d.xs d.ys Z T).map fun b => (a,b) := rfl

/-- In either order the integer budget test is exactly the published
meter test using the quota computed by the orientation front. -/
theorem DenseEntry.meters (d : DenseEntry r body P s z) (f g : ℕ) :
    (∀ a : (leftData r f).Draw, (leftData r f).Pass a ↔
      r.u+r.v+(leftData r f).K a ≤ (z.mem 212).toNat) ∧
    (∀ a : (rightData r g).Draw, (rightData r g).Pass a ↔
      r.u+r.v+(rightData r g).K a ≤ (z.mem 212).toNat) := by
  rw [d.quota, Int.toNat_natCast]
  exact ⟨fun _ => Iff.rfl, fun _ => by rw [Nat.add_comm r.u r.v]; rfl⟩

#print axioms Sources.input
#print axioms DenseEntry.positive
#print axioms DenseEntry.orders_ready
#print axioms orders_eq
#print axioms DenseEntry.meters

end CVPRelease.OrientSwitch
