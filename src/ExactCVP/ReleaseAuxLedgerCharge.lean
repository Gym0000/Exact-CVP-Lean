import ExactCVP.ReleaseAuxLedgerArithmetic

/-! # The actual summands of the wrapped auxiliary call -/
namespace CVPRelease.AuxLedger

open LinftySVP.Algorithm (State bits)
open SpineBudget (rowLimit residual volume)
open AuxEntry (Job Valid plan)
open AuxSeal (args child problem ports next step last)
open ForestLoop (Batch)

variable {m n d b w U V F L pc grow : ℕ} {j : Job m n} {ok : Valid j} {s : State}

/-- The PC argument is the entry of the inner 5013-instruction program.
The array begins 324 instructions later, at the cache's actual frontier. -/
abbrev ArrayBounds (j : Job m n) (pc b : ℕ) :=
  LayerPrice.Bounds j.args j.cols j.rhs j.den j.packedBase j.child j.cur.cut
    j.cacheBase j.rows j.raw (pc+324) b

theorem array_mono (h : ArrayBounds j pc w) (le : w ≤ b) : ArrayBounds j pc b := by
  have a := h.shape
  have c := h.current
  exact ⟨⟨a.ambient.trans le,a.original.trans le,a.rank.trans le,a.split.trans le,
    a.exponent.trans le,a.index.trans le,a.confidence.trans le,a.cut.trans le,
    a.frontier.trans le,a.partition⟩,h.columns.widen le,h.denominator.trans le,
    h.numerator.trans le,h.divisor.trans le,fun i k => (h.children i k).trans le,
    h.count.trans le,⟨c.scale.trans le,fun i => (c.before i).trans le,
      fun i => (c.target i).trans le,fun i k => (c.entry i k).trans le⟩,
    h.colsPtr.trans le,h.childPtr.trans le,h.cachePtr.trans le,h.position.trans le⟩

/-- In particular no bound on the *value* of the child count is needed
to pay for transferring and restoring that count. -/
theorem count_bits (h : ArrayBounds j pc b) (ok : Valid j) :
    (child ok).length = j.rows.length ∧ bits (j.rows.length : ℤ) ≤ b ∧
      (child ok).length.size ≤ b := by
  have eq : (child ok).length = j.rows.length := by
    rw [AuxSeal.child_eq,SpineLaw.reindex,List.length_map]
  exact ⟨eq,h.count,by rw [eq]; exact h.count⟩

/-- The header window has upper register bound 258. Its last PC is
exactly the array entry, so one position bound suffices. -/
theorem header_le (h : ArrayBounds j pc b) :
    AuxEntry.headerPrice j (pc+316) ≤ header b := by
  have hn : n.size ≤ b := (Setup.size_self _).trans h.shape.original
  have hl : j.cur.cols.size ≤ b := (Setup.size_self _).trans h.shape.rank
  have hi : j.cur.result.index.size ≤ b := (Setup.size_self _).trans h.shape.index
  have hf : j.afterCache.size ≤ b := h.shape.frontier
  have band : n.size + j.cur.cols.size + j.cur.result.index.size + j.afterCache.size ≤ 4*b := by
    omega
  have pos : (max 258 (pc+324)).size ≤ b := by
    rw [max_eq_right (by omega : 258 ≤ pc+324)]
    exact h.position
  rw [AuxEntry.headerPrice,AuxEntry.installPrice,MatVec.price_eq]
  change WindowTable.unitPoly (max 258 (pc+324)).size
    (n.size + j.cur.cols.size + j.cur.result.index.size + j.afterCache.size) * 8 ≤
      WindowTable.unitPoly b (4*b) * 8
  unfold WindowTable.unitPoly
  gcongr

/-- The auxiliary prefix ends before the two-instruction bump in the
general table price. The underlying cache and child array are the same. -/
theorem table_identity (ok : Valid j) (pc : ℕ) :
    AuxEntry.tableCost ok pc + Transfers.price LayerTables.bump (plan ok).next.size =
      LayerTables.prefixFee j.args j.raw j.cols j.rhs j.den j.packedBase j.child
        j.cur.cut j.cacheBase j.rows ok.context pc := rfl

theorem table_le (ok : Valid j) (h : ArrayBounds j pc b) :
    AuxEntry.tableCost ok (pc+324) ≤ (j.rows.length+1)*LayerPrice.R b :=
  (Nat.le_add_right ..).trans ((table_identity ok _).trans_le (LayerPrice.prefix_le ok.context h))

/-- All worker hypotheses concern their exact inputs, including the finite
support maximum in completion. No price for a composed stage is a field. -/
structure Components (ok : Valid j) (L pc b U : ℕ) : Prop where
  cache : LayerCache.price j.free j.X j.y j.D pc ≤ U
  layer : ArrayBounds j pc b
  chart : AuxChart.cost j.cols j.rhs j.den j.cut_le (plan ok).next (pc+1082) ≤ U
  publish : AuxPublish.cost (problem ok) (next ok) j.cur.result.index (pc+1305)
    (j.rows.length : ℤ) ≤ U
  forest : ForestSwitch.price (args ok) j.basis j.point j.cur.variance (child ok)
    false (ports ok) L (pc+1353) ≤ volume (args ok)*U
  finish : AuxFinish.completionCost (Batch.fromArgs (args ok)) (step ok)
    (pc+1353+3175) m (AuxWalk.width (args ok) j.basis j.point j.cur.variance
      (child ok) (problem ok)) ≤ ((args ok).slots+1)*U

/-- A common width and a common per-item envelope can be chosen after
bounding the different components separately. -/
theorem Components.mono (h : Components ok L pc w U) (width : w ≤ b) (unit : U ≤ V) :
    Components ok L pc b V :=
  ⟨h.cache.trans unit,array_mono h.layer width,h.chart.trans unit,h.publish.trans unit,
    h.forest.trans (Nat.mul_le_mul_left _ unit),h.finish.trans (Nat.mul_le_mul_left _ unit)⟩

theorem Components.price_le (h : Components ok L pc b U) :
    AuxSeal.price ok L pc ≤
      U + (header b + (j.rows.length+1)*LayerPrice.R b) + U + U +
        (volume (args ok)*U + ((args ok).slots+1)*U) :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h.cache
    (Nat.add_le_add (header_le h.layer) (table_le ok h.layer))) h.chart) h.publish)
    (Nat.add_le_add h.forest h.finish)

/-- Additional scalar and space inputs for the caller. All other pointer
and instruction widths used by the overhead follow from the array bounds. -/
structure Split (ok : Valid j) (F grow L : ℕ) (s : State) (b U : ℕ) : Prop
    extends Components ok L (s.pc+31) b U where
  free : j.free = F+9
  saved : RiseFrame.savedWidth s.mem ≤ b
  increment : grow.size ≤ b
  growth : last ok ≤ F + grow

namespace Split

theorem mono (h : Split ok F grow L s w U) (width : w ≤ b) (unit : U ≤ V) :
    Split ok F grow L s b V :=
  ⟨h.toComponents.mono width unit,h.free,h.saved.trans width,h.increment.trans width,h.growth⟩

theorem start_bits (h : Split ok F grow L s b U) : F.size ≤ b := by
  have le : F ≤ j.free := h.free ▸ Nat.le_add_right ..
  exact (Nat.size_le_size (le.trans j.extent)).trans h.layer.shape.frontier

theorem end_bits (h : Split ok F grow L s b U) : (last ok).size ≤ b+1 :=
  last_bits h.start_bits h.increment h.growth

/-- This estimate retains the exact child count and the one-time charges. -/
theorem detailed (h : Split ok F grow L s b U) (rank : j.cur.cols ≤ residual n d) :
    AuxSeal.charge ok F L s ≤
      header b + frame b + (j.rows.length+1)*LayerPrice.R b + (rowLimit n d+1)*(4*U) := by
  obtain ⟨slots,vol⟩ := multiplicities ok rank
  exact (timeBound_le (AuxSeal.price ok L (s.pc+31)) h.start_bits h.saved h.increment
    h.growth).trans ((Nat.add_le_add_right h.price_le _).trans (combine vol slots b U))

theorem charge_le (h : Split ok F grow L s b U)
    (rows : j.rows.length ≤ rowLimit n d) (rank : j.cur.cols ≤ residual n d) :
    AuxSeal.charge ok F L s ≤ fee n d b U :=
  (h.detailed rank).trans (round_up rows b U)

theorem consume (h : Split ok F grow L s b U)
    (rows : j.rows.length ≤ rowLimit n d) (rank : j.cur.cols ≤ residual n d)
    (room : fee n d b U ≤ V) :
    AuxSeal.charge ok F L s ≤ V ∧ last ok ≤ F + grow :=
  ⟨(h.charge_le rows rank).trans room,h.growth⟩

end Split

#print axioms array_mono
#print axioms count_bits
#print axioms header_le
#print axioms table_identity
#print axioms table_le
#print axioms Components.price_le
#print axioms Split.mono
#print axioms Split.charge_le
#print axioms Split.consume

end CVPRelease.AuxLedger
