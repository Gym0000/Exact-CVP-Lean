import ExactCVP.ReleaseLayerPriceData

/-! # Data at arbitrary projection cuts

The inherited denominator can differ from a new product of denominators.
We give both versions, starting with the actual Gram operations. The replay
bound uses the changes of the greedy algorithm on the original wire.
-/

namespace CVPRelease.LayerPrice

open LinftySVP.Algorithm (Program State bits bits_mul_bound)
open ForestArgs (Args)
open GramCore (Data Column)
open GramRebase (Represents cache projected scale current stageWidth)
open GramScale (columns rhs)
open PickScan (Fraction)
open Spec (Basis Coeff cvpBits)
open RationalChart (projectOff)
open LayerTables (Context prefixCode)
open LayerScale (Feed)
open CVP.Parameters (Cost HasRate)

variable {m n k j L w : ℕ} {A : Basis m n} {t : Fin m → ℚ} {X : Data m n}
    {y : Column m} {D : ℤ}

/-- Integer columns left by the actual cut, in column-major order. -/
def suffix (X : Data m n) (y : Column m) (j : ℕ) : Data m (n-j) :=
  fun c r => projected X y j r c

/-- All three inputs for the next layer, before any cache measurement. -/
structure Layer (A : Basis m n) (t : Fin m → ℚ) (X : Data m n) (y : Column m)
    (D : ℤ) (w : ℕ) : Prop where
  rep : Represents X y D A t
  full : LinearIndependent ℚ A.col
  data : DataFits X y D w

abbrev Canonical (A : Basis m n) (t : Fin m → ℚ) (w : ℕ) :=
  Layer A t (columns A t) (rhs A t) (Twice.inputDen A t) w

theorem original (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ)
    (size : (cvpBits A t).length ≤ w) : Canonical A t w :=
  ⟨GramRebase.original A t,full,DataFits.of_wire full t size⟩

theorem Layer.small (a : Layer A t X y D w) :
    ChartPack.Small (cache D X y) (expanded w) := a.data.cache_small a.rep a.full

/-- The same input bound covers every integer table cut, including zero
and the full cut. This accounts for the extra factor D in the new scale. -/
theorem Layer.project (a : Layer A t X y D w) (hj : j ≤ n) :
    Layer (Projector.image A j) (projectOff A j t)
      (suffix X y j) (GramCore.run X y j).target (scale X y D j) (expanded w) := by
  obtain ⟨pos,cols,vec⟩ := a.rep.at_cut a.full hj
  have repr : Represents (suffix X y j) (GramCore.run X y j).target (scale X y D j)
      (Projector.image A j) (projectOff A j t) := by
    refine ⟨pos,fun c => ?_,vec⟩
    funext r
    rw [GramCore.basis_col, ← GramInteger.cast_apply]
    exact cols r c
  have all := GramInteger.run_bounded (B := w) (a.rep.independent a.full)
    a.data.columns.1 a.data.columns.2 j
  have store := a.data.store
  have le := (Nat.le_add_right ..).trans store
  exact ⟨repr, Projector.image_independent A a.full j,
    a.data.ambient.trans (le_expanded _),
    (Nat.sub_le ..).trans (a.data.rank.trans (le_expanded _)),
    ⟨fun c r => (all.cols (Pick.offset j c) r).trans le, fun r => (all.target r).trans le⟩,
    (bits_mul_bound ..).trans ((Nat.add_le_add all.denom a.data.denominator).trans store)⟩

/-- From the original wire, uniformly for all actual greedy replays. -/
theorem replay (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ) (tapes : Greedy.Tapes n)
    (i : ℕ) :
    Layer (Greedy.replay A tapes i).basis t (current A t tapes i) (rhs A t)
      (Twice.inputDen A t) (stageWidth (cvpBits A t).length) := by
  have dims := InputBounds.input full t
  have le : (cvpBits A t).length ≤ stageWidth (cvpBits A t).length := Nat.le_add_left ..
  exact ⟨GramRebase.at_stage t tapes full i,(Greedy.replay_represents A tapes full i).independent,
    dims.rows.trans le,dims.cols.trans le,GramRebase.stage_small t tapes full i,
    (CacheRAM.wire_den A t).2.trans le⟩

theorem replay_projection (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ)
    (tapes : Greedy.Tapes n) (i : ℕ) (hj : j ≤ n) :
    let B := (Greedy.replay A tapes i).basis
    let Z := current A t tapes i
    let v := rhs A t
    let d := scale Z v (Twice.inputDen A t) j
    let b := expanded (stageWidth (cvpBits A t).length)
    Layer (Projector.image B j) (projectOff B j t) (suffix Z v j)
      (GramCore.run Z v j).target d b ∧
      ChartPack.Small (cache d (suffix Z v j) (GramCore.run Z v j).target) (expanded b) := by
  have a := (replay full t tapes i).project hj
  exact ⟨a,a.small⟩

/-- Converting a bounded rational projection back to its own canonical
wire is also polynomial. This form is compatible with Handoff.shared. -/
def wireSize (w : ℕ) := 4*Nat.pow (w+1) 3

theorem wireSize_rate {f : Cost} (hf : HasRate f 0) :
    HasRate (fun n L => wireSize (f n L)) 0 :=
  LinkRate.scale_rate 4 (SvcRate.pow_rate (hf.add (LinkRate.const_rate 1)) 3)

theorem canonical (full : LinearIndependent ℚ A.col) (hm : m ≤ w) (hn : n ≤ w)
    (project : ProjectionBits.Bounds w A t) : Canonical A t (wireSize w) := by
  obtain ⟨matrix,target⟩ := project.inputs
  exact original full t (Wire.cvpBits_length_le_cubic A t hm hn
    (fun i r => (matrix i r).size) (fun i => (target i).size))

/-- Control all *canonical* suffixes of any bounded original wire by one
number. There is no iteration of a bit-growth bound along the spine. -/
def projectionWidth (w : ℕ) := w + Nat.pow (w+w+w+2) 4

theorem projectionWidth_rate {f : Cost} (hf : HasRate f 0) :
    HasRate (fun n L => projectionWidth (f n L)) 0 :=
  hf.add (SvcRate.pow_rate (((hf.add hf).add hf).add (LinkRate.const_rate 2)) 4)

theorem canonical_projection (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ)
    (len : (cvpBits A t).length ≤ w) (hj : j ≤ n) :
    Canonical (Projector.image A j) (projectOff A j t) (wireSize (projectionWidth w)) := by
  have h := InputBounds.input full t
  have hm := h.rows.trans len
  have hn := h.cols.trans len
  have base : w ≤ projectionWidth w := Nat.le_add_right ..
  have bound : ProjectionBits.poly m n (cvpBits A t).length ≤ projectionWidth w := by
    apply (ProjectionBits.poly_le_fourth ..).trans
    unfold projectionWidth
    rw [Nat.pow_eq]
    apply le_trans _ (Nat.le_add_left ..)
    gcongr
  have proj := (ProjectionBits.bounds full h.matrix h.target).suffix hj
  apply canonical (Projector.image_independent A full j) (hm.trans base)
    ((Nat.sub_le ..).trans (hn.trans base))
  exact ⟨fun k hk r => (proj.target k hk r).mono bound,
    fun k hk c r => (proj.column k hk c r).mono bound,
    fun k hk => (proj.normSq k hk).mono bound,
    fun c r => (proj.gs c r).mono bound,fun c => (proj.lengthSq c).mono bound⟩

/-- The direct and both warm targets use the same public width. -/
theorem table_projection {q margin : ℚ} (a : InputBounds.TableInput A t q margin L)
    (hj : j ≤ n) :
    Canonical (Projector.image A j) (projectOff A j t) (wireSize (InputBounds.W L)) := by
  have dims := InputBounds.input a.independent t
  exact canonical (Projector.image_independent A a.independent j) (dims.rows.trans a.target.length)
    ((Nat.sub_le ..).trans (dims.cols.trans a.target.length)) (a.target.image hj)

theorem projected_rates :
    HasRate (fun _ L => R (expanded (expanded (stageWidth L)))) 0 ∧
    HasRate (fun _ L => R (expanded (wireSize (projectionWidth L)))) 0 ∧
    HasRate (fun _ L => R (expanded (wireSize (InputBounds.W L)))) 0 :=
  ⟨R_rate (expanded_rate (expanded_rate GramRebase.stage_rate)),
    R_rate (expanded_rate (wireSize_rate (projectionWidth_rate LinkRate.length_rate))),
    R_rate (expanded_rate (wireSize_rate InputBounds.W_rate))⟩

/-- Consume either an inherited or a canonical layer. Only the independent
control parameters and the calling convention remain. -/
theorem Layer.placed {x : Args} {p : Fraction} {s : State} {P : Program} {Q : ℚ}
    {A : Basis m (15*x.d+x.tail)} {X : Data m (15*x.d+x.tail)} {g ch G : ℕ}
    {xs : List (Coeff (15*x.d+x.tail-k))}
    (a : Layer A t X y D w) (h : Context x p G xs.length m k)
    (entry : Feed x X y D g ch k xs p s)
    (addr : s.mem 184 = (G:ℤ)) (cells : CacheRAM.Materialized G (cache D X y) s.mem)
    (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q)
    (c : Controls x p xs s.pc w) (site : Guest.Placed P s.pc (prefixCode s.pc)) :
    ∃ z i, Placed P s z i (expanded w) x X y D g ch k G xs p Q h :=
  placed_of_inputs h entry addr cells a.rep a.full pos eq c a.data site

#print axioms suffix
#print axioms Layer.project
#print axioms replay_projection
#print axioms canonical_projection
#print axioms table_projection
#print axioms projected_rates
#print axioms Layer.placed
end CVPRelease.LayerPrice
