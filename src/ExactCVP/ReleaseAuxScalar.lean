import ExactCVP.ReleaseListRise
import ExactCVP.ReleaseRootDigits
import ExactCVP.ReleaseLayerPrice
import ExactCVP.ReleaseAuxRate

/-! # The shared row preparation and actual selection at a popped layer

No estimate on a sampled root is a hypothesis. The child budget enters
the root magnitude only once, including on every unsuccessful path.
-/
namespace CVPRelease.AuxScalar
open LinftySVP.Algorithm (bits)
open AuxEntry (Job Valid plan)
open AuxSeal (args next child problem step)
open ForestLoop (Batch)
open CVP.Parameters (Cost HasRate)

def wide (b : ℕ) := b + RootDigits.budget b b b b b

def amount (b : ℕ) := AuxRate.Unit (wide b)

theorem wide_rate {B : Cost} (h : HasRate B 0) : HasRate (fun n L => wide (B n L)) 0 :=
  h.add (RootDigits.budget_rate h h h h h)

theorem rate {B : Cost} (h : HasRate B 0) : HasRate (fun n L => amount (B n L)) 0 :=
  AuxRate.Unit_rate (wide_rate h)

theorem le_wide (b : ℕ) : b ≤ wide b := Nat.le_add_right ..

variable {m n b pc : ℕ} {j : Job m n} {ok : Valid j}

abbrev ArrayBounds (j : Job m n) (pc b : ℕ) :=
  LayerPrice.Bounds j.args j.cols j.rhs j.den j.packedBase j.child j.cur.cut
    j.cacheBase j.rows j.raw (pc+324) b

structure Bounds (ok : Valid j) (pc b : ℕ) : Prop where
  fields : ArrayBounds j pc b
  before : (plan ok).next.size ≤ b
  margin : bits j.margin.num ≤ b ∧ bits j.margin.den ≤ b
  code : (pc+1082).size ≤ b
  wire : LevelBits.inputWidth j.basis j.point ≤ b
  variance : ScalarBounds.ratBits j.cur.variance ≤ b
  reserve : (step ok).size ≤ b
  count : (args ok).reps.size ≤ b
  slots : (args ok).slots.size ≤ b

variable (h : Bounds ok pc b)
include h

theorem rows : CacheLeaf.rowBits j.current j.cut_le ≤ b := by
  have ar := h.fields.current
  unfold CacheLeaf.rowBits
  simp only [LevelBits.maximum_le_iff,max_le_iff,ScalarBounds.bits_eq_size]
  exact fun i => ⟨ar.target _, fun r => ar.entry _ r⟩

theorem empty : (problem ok).width [] ≤ b := by
  have f := h.fields
  have nle : n ≤ b := f.shape.original
  exact TabSelect.dataWidth_le_iff.mpr
    ⟨fun i r => f.columns.1 r i,f.columns.2,fun i => Fin.elim0 i,
      (Setup.size_self n).trans nle,f.denominator,h.margin.1,h.margin.2⟩

theorem roots :
    AuxWalk.width (args ok) j.basis j.point j.cur.variance (child ok) (problem ok) ≤ wide b := by
  have f := h.fields
  have mb := f.shape.ambient
  have l : j.rank ≤ b := f.shape.dim
  have rank : n ≤ b := f.shape.original
  have seed : RootDigits.Rows b (child ok) := by
    rw [AuxSeal.child_eq]
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
    exact fun k => f.children i _
  have bound : RootDigits.width j.basis j.point j.cur.variance n (child ok) ≤ wide b := by
    obtain ⟨A,t⟩ := LevelBits.inputWidth_le_iff.mp h.wire
    exact (RootDigits.width_le A t (CenterBits.fits_iff.mpr h.variance) ok.positive seed).trans
      (Nat.add_le_add_left (RootDigits.budget_mono mb l rank le_rfl le_rfl) _)
  refine (AuxWalk.width_le (W:=wide b) ?_).trans (max_le ((empty h).trans (le_wide _)) le_rfl)
  intro ys hy
  exact RootDigits.rows_iff.mpr ((RootDigits.from_input ok.projected.2 ok.ctx.positive
    ok.positive hy).trans bound)

theorem selector :
    AuxFinish.completionCost (Batch.fromArgs (args ok)) (step ok) (pc+1353+3175) m
      (AuxWalk.width (args ok) j.basis j.point j.cur.variance (child ok) (problem ok)) ≤
      ((args ok).slots+1) * amount b := by
  have l : j.rank ≤ wide b := h.fields.shape.dim.trans (le_wide _)
  have k := j.cut_le.trans l
  have small : AuxRate.Small (Batch.fromArgs (args ok)) (step ok) (wide b) :=
    ⟨l,AuxRate.base_bits l k (h.before.trans (le_wide _)),h.reserve.trans (le_wide _),
     h.count.trans (le_wide _),h.slots.trans (le_wide _)⟩
  have pos : (pc+1353+3175).size ≤ wide b+13 := by
    rw [show pc+1353+3175 = pc+1082+3446 by omega]
    exact AuxRate.offset (h.code.trans (le_wide _)) (by decide)
  exact (AuxRate.finish_le small (h.fields.shape.ambient.trans (le_wide _))
    (roots h) pos).trans (Nat.mul_le_mul_left _ (Nat.le_add_left ..))

theorem chart :
    AuxChart.cost j.cols j.rhs j.den j.cut_le (plan ok).next (pc+1082) ≤ amount b :=
  (AuxRate.chart_le (l:=j.cur.cols) (h.fields.shape.dim.trans (le_wide _))
    (h.fields.shape.cut.trans (le_wide _)) ((rows h).trans (le_wide _))
    (h.before.trans (le_wide _)) (h.code.trans (le_wide _))).trans
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

theorem publish :
    AuxPublish.cost (problem ok) (next ok) j.cur.result.index (pc+1305) (j.rows.length:ℤ) ≤
      amount b := by
  have l : j.rank ≤ wide b := h.fields.shape.dim.trans (le_wide _)
  have k := j.cut_le.trans l
  have low := (AuxSeal.earlier ok).1
  have pos : (pc+1305+12).size ≤ wide b+13 := by
    rw [show pc+1305+12 = pc+1082+235 by omega]
    exact AuxRate.offset (h.code.trans (le_wide _)) (by decide)
  have ptr : (problem ok).target ≤ (plan ok).next :=
    (Nat.le_add_right ..).trans (j.score_end.trans low)
  have mat : (problem ok).matrix ≤ (plan ok).next :=
    (LayerCache.order j.free m n j.cur.start).2.1.trans ptr
  exact (AuxRate.publish_le (c:=(j.rows.length:ℤ)) (pc:=pc+1305) (D:=problem ok) (h.fields.shape.ambient.trans (le_wide _)) l
    (h.fields.shape.index.trans (le_wide _))
    ((Nat.size_le_size mat).trans (h.before.trans (le_wide _)))
    ((Nat.size_le_size ptr).trans (h.before.trans (le_wide _)))
    ((empty h).trans (le_wide _)) (h.fields.count.trans (le_wide _))
    (AuxRate.next_bits l k (h.before.trans (le_wide _))) pos).trans
      ((Nat.le_add_left ..).trans (Nat.le_add_right ..))

#print axioms wide
#print axioms rate
#print axioms rows
#print axioms empty
#print axioms roots
#print axioms selector
#print axioms chart
#print axioms publish
end CVPRelease.AuxScalar
