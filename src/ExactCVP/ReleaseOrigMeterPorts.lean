import ExactCVP.ReleaseOrigMeterPrefix

/-!
# Shared output addresses and the actual switch call

The port values are functions of the original cut, child count and incoming
frontier. They can be passed to a forest pricing theorem without first
constructing a memory, an execution or a proof of a context.
-/

namespace CVPRelease.OrigMeter

open LinftySVP.Algorithm (State)
open RootReturn (Data)
open ListSpine (children variance pick seed arguments law Entry)
open OriginalCast (widen width cut basis child chart request base)
open ForestLoop (Batch)
open TreeTailRate (PortBits)
open LayerPrice (cursor)

variable {m n f g ch G pc L b H grow v w : ℕ} {D : Data m n} {s : State}
  {C : children D} {hd : 15*D.d ≤ n}

/-- The four bases in the order used by FreshForest. -/
def tables (m n k N f : ℕ) : FreshForest.Ports :=
  let rows := WeightFrame.frontier f m n k N
  ⟨WeightFrame.sumBase f m n k N, WeightFrame.records f m n k N, rows,
    rows + k*n + k + k⟩

def outputs (D : Data m n) {q : ℚ} (C : SpineLaw.Rows (SpineLaw.rank D.A q)) (f : ℕ) :=
  tables m n (Projector.step D.A q n).cut.val C.length f

def forestArgs (D : Data m n) {q : ℚ} (C : SpineLaw.Rows (SpineLaw.rank D.A q)) (f : ℕ) :=
  OriginalCast.args D.A q D.d D.a (base D.A q C f)

abbrev actualPorts {q : ℚ} {xs : SpineLaw.Rows (SpineLaw.rank D.A q)}
    (ctx : OriginalCast.Room hd D.A q D.a f G xs (seed D)) :=
  LayerTables.ports (OriginalCast.args D.A q D.d D.a f) (seed D) G
    (child (widen hd) D.A q xs).length m (cut (widen hd) D.A q) ctx

theorem ports_eq (ctx : Context hd f G C) : actualPorts ctx = outputs D C f := by
  change tables m (width n D.d) (cut (widen hd) D.A (variance D))
    (child (widen hd) D.A (variance D) C).length f = _
  rw [OriginalCast.child_length,OriginalCast.cut_eq,widen hd]
  rfl

theorem request_eq (ctx : Context hd f G C) : request ctx = forestArgs D C f := by
  rw [request,OriginalCast.base_eq]
  rfl

/-- Equality at the old rank, including the end of the two-word variance pairs. -/
theorem output_layout (D : Data m n) (C : children D) (f : ℕ) :
    let p := outputs D C f
    let k := (pick D).cut.val
    f ≤ p.table ∧ p.table + C.length*(n-k) + 4*C.length = p.sums ∧
    p.sums + C.length = p.rows ∧ p.rows + k*n + k + k = p.qs ∧
    p.qs + 2*k = (forestArgs D C f).f := by
  intro p k
  obtain ⟨_,_,hr,hs⟩ := WeightFrame.capacity f m n k C.length
  refine ⟨LayerTables.earlier ..,hs,hr,rfl,?_⟩
  change f + WeightFrame.allocation m n k C.length + k*n + k + k + 2*k =
    f + (WeightFrame.allocation m n k C.length + k*n + 4*k)
  omega

theorem output_bits (D : Data m n) (C : children D) (f : ℕ)
    (hb : (forestArgs D C f).f.size ≤ b) : PortBits (outputs D C f) b := by
  obtain ⟨_,a,c,d,e⟩ := output_layout D C f
  have small {i : ℕ} (le : i ≤ (forestArgs D C f).f) : i.size ≤ b :=
    (Nat.size_le_size le).trans hb
  constructor <;> apply small <;> omega

theorem cursor_le (ctx : Context hd f G C) (bounds : PrefixBounds hd f g ch G C pc b) :
    (forestArgs D C f).f.size ≤ cursor b ∧ PortBits (outputs D C f) (cursor b) := by
  have le : (chart ctx).next.size ≤ cursor b :=
    (LayerPrice.cursor_le ctx bounds.shape bounds.count).2
  rw [OriginalCast.base_eq] at le
  exact ⟨le,output_bits D C f le⟩

/-- Exact array fit at the post-chart frontier for every positive reader. -/
theorem fit (ctx : Context hd f G C) (pos) :
    let t := Batch.fromArgs (forestArgs D C f)
    TreeHead.Fit (FreshForest.args t (outputs D C f) t.base 0 0) (reader hd C pos) := by
  have h := LayerTables.fit _ _ _ _ _ _ ctx (q := reader hd C pos) rfl
    (f := (chart ctx).next) le_rfl
  rw [← ports_eq ctx]
  change TreeHead.Fit (FreshForest.args (Batch.fromArgs (forestArgs D C f)) (actualPorts ctx)
    (forestArgs D C f).f 0 0) (reader hd C pos)
  have eq := OriginalCast.base_eq ctx
  change TreeHead.Fit (FreshForest.args (Batch.fromArgs (arguments D (chart ctx).next))
    (actualPorts ctx) (chart ctx).next 0 0) (reader hd C pos) at h
  rw [eq] at h
  exact h

/-- The switch starts after the 5459-instruction spine and the 760-instruction
prefix. Its program length argument is the actual host length. -/
theorem price_eq (ctx : Context hd f G C) (L pc : ℕ) :
    ForestSwitch.price (request ctx) (basis (widen hd) D.A) D.t (variance D)
      (child (widen hd) D.A (variance D) C) true (actualPorts ctx) L (pc+5459+760) =
      ForestSwitch.price (forestArgs D C f) (basis (widen hd) D.A) D.t (variance D)
        (child (widen hd) D.A (variance D) C) true (outputs D C f) L (pc+5459+760) := by
  rw [ports_eq]
  exact congrArg (fun F => ForestSwitch.price (arguments D F) (basis (widen hd) D.A)
    D.t (variance D) (child (widen hd) D.A (variance D) C) true (outputs D C f) L
    (pc+5459+760)) (OriginalCast.base_eq ctx)

theorem charge_eq (ctx : Context hd f G C) (g ch L pc : ℕ) :
    OriginalCast.charge ctx D.t g ch L (pc+5459) =
      OriginalCast.prefixPrice ctx D.t g ch (pc+5459) +
      ForestSwitch.price (forestArgs D C f) (basis (widen hd) D.A) D.t (variance D)
        (child (widen hd) D.A (variance D) C) true (outputs D C f) L (pc+5459+760) :=
  congrArg (_ + ·) (price_eq ctx L pc)

theorem volume_eq (D : Data m n) (C : children D) (f : ℕ) :
    let x := forestArgs D C f
    SpineBudget.volume x = SpineBudget.listVolume n D.d D.a ∧
    TreeTailRate.volume x.reps x.arrivals x.cap = SpineBudget.listVolume n D.d D.a ∧
    x.slots = OriginalCast.slots n D.d D.a :=
  ⟨rfl,Nat.mul_comm ..,rfl⟩

/-- A common scalar for the two branch interfaces. Only bit lengths of
addresses appear in the charge. -/
def switchWidth (n a w v : ℕ) := cursor (priceWidth n a w v) + spaceWidth n w

/-- Numerical inputs at the switch and at each of its two actual entry labels.
The count test governs which nonempty reader obligations are relevant. -/
structure SwitchInputs (hd : 15*D.d ≤ n) (C : children D) (f L pc b : ℕ) : Prop where
  valid : (forestArgs D C f).Valid
  full : LinearIndependent ℚ (basis (widen hd) D.A).col
  positive : 0 < variance D
  high : 265 ≤ (forestArgs D C f).f
  index : (forestArgs D C f).i = (Projector.step (basis (widen hd) D.A) (variance D) n).index
  ports : PortBits (outputs D C f) b
  count : (child (widen hd) D.A (variance D) C).length.size ≤ b
  labels : ∀ j ≤ 9537, (pc+j).size ≤ b
  vacant : VacantRate.Sizes (forestArgs D C f) L (pc+5459+760+1) b
  fresh : ∀ pos, TreeTailRate.Inputs (forestArgs D C f) (reader hd C pos)
    (ForestSwitch.start (pc+5459+760)) b
  fields : ∀ pos, HeadRate.ReaderSize (reader hd C pos) b
  fit : ∀ pos, let t := Batch.fromArgs (forestArgs D C f)
    TreeHead.Fit (FreshForest.args t (outputs D C f) t.base 0 0) (reader hd C pos)

theorem reader_mono {d r k u : ℕ} {q : EndLeaf.Request d r m k}
    (h : HeadRate.ReaderSize q u) (le : u ≤ b) : HeadRate.ReaderSize q b :=
  ⟨h.ambient.trans le,h.rank.trans le,h.orig.trans le,h.index.trans le,h.level.trans le,
    h.wire.trans le,h.scale.trans le,h.children.trans le,h.words.trans le⟩

theorem switch_inputs (h : Entry D H g G s) (data : Fields D w) (loc : Site H grow s.pc L v)
    (mem : C ∈ (law D).support) (words : Signed C w) (ctx : Context h.split f G C)
    (bounds : PrefixBounds h.split f g ch G C s.pc (priceWidth n D.a w v)) :
    SwitchInputs h.split C f L s.pc (switchWidth n D.a w v) := by
  let u := priceWidth n D.a w v
  let B := switchWidth n D.a w v
  have cur : cursor u ≤ B := Nat.le_add_right ..
  have sp : spaceWidth n w ≤ B := Nat.le_add_left ..
  have rd : readerWidth n w ≤ B := (Nat.le_add_right ..).trans sp
  have large : u ≤ B := (show u ≤ cursor u by unfold cursor; omega).trans cur
  have lab : v+15 ≤ B := (show v+15 ≤ operandWidth n D.a w v from Nat.le_add_left ..).trans
    ((LayerPrice.le_expanded _).trans large)
  have all (j : ℕ) (hj : j ≤ 9537) : (s.pc+j).size ≤ B := (loc.offset hj).trans lab
  have sh := bounds.shape
  have addr := (cursor_le ctx bounds).1.trans cur
  have arg : VacantRate.Bounds (forestArgs D C f) B :=
    ⟨sh.original.trans large,sh.rank.trans large,sh.split.trans large,sh.exponent.trans large,
      sh.index.trans large,sh.confidence.trans large,addr⟩
  have hy := h.save.inputs.valid.2
  have tape := tape_le data hy h.full h.positiveWidth h.split mem
  refine ⟨ForestArgs.list_valid h.positive h.split,OriginalCast.full_cast (widen h.split) h.full,
    h.positiveWidth,ctx.high.trans (OriginalCast.base_le ..),
    OriginalCast.index_eq ..,output_bits _ _ _ addr,bounds.count.trans large,all,
    ⟨arg,loc.host.trans (by omega),all 6220 (by decide)⟩,?_,?_,fit ctx⟩
  · intro pos
    exact ⟨arg.rank,arg.current,arg.split,arg.exponent,arg.index,arg.confidence,arg.pointer,
      all 7502 (by decide),(tape pos).trans sp⟩
  · exact fun pos => reader_mono (reader_size data hy h.split mem words pos) rd

#print axioms actualPorts
#print axioms tables
#print axioms outputs
#print axioms forestArgs
#print axioms switchWidth
#print axioms ports_eq
#print axioms request_eq
#print axioms output_layout
#print axioms output_bits
#print axioms cursor_le
#print axioms fit
#print axioms price_eq
#print axioms charge_eq
#print axioms volume_eq
#print axioms reader_mono
#print axioms switch_inputs

end CVPRelease.OrigMeter
