import ExactCVP.ReleaseEndLeafResources

/-! # Deriving all operand widths and accepting the prepared cache -/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Prepared Bases)

variable {d r D k H Y p dst : ℕ} {c : Prepared d r D k} {a : Bases}
    {m u : Memory} {W : Window}
variable {P : Program} {s y z u' v : State} {rev X V : ℕ}

/-- These widths are logical parameters of the certificate. No scan of
the child list or the rational input occurs in the RAM text. -/
def fieldWidth (c : Prepared d r D k) :=
  LevelBits.H D (15*d+r) (LevelBits.inputWidth c.A c.t) (ScalarBounds.ratBits c.variance) c.J

def childWidth (c : Prepared d r D k) :=
  RationalReader.maximum fun i => LevelBits.suffixWidth (c.xs.get i)

theorem childWidth_iff : childWidth c ≤ Y ↔ c.leaf.Small Y := by
  rw [childWidth,LevelBits.maximum_le_iff]
  exact forall_congr' fun _ => LevelBits.suffixWidth_le_iff

theorem fieldWidth_le (c : Prepared d r D k) :
    fieldWidth c ≤ 16 * (D+(15*d+r)+LevelBits.inputWidth c.A c.t+
      ScalarBounds.ratBits c.variance+c.J+1)^6 := LevelBits.H_le_sixth ..

theorem chart_of_widths (full : LinearIndependent ℚ c.A.col)
    (hb : ∀ i j, Spine.Fits X (c.A i j)) (ht : ∀ i, Spine.Fits X (c.t i))
    (hq : 0 < c.Q) (hv : Spine.Fits V c.variance) :
    PickRow.Chart c.leaf (LevelBits.H D (15*d+r) X V c.J) :=
  LevelBits.fields full hb ht (c.variance_pos hq) hv c.M c.J c.hk

theorem chart (full : LinearIndependent ℚ c.A.col) (hq : 0 < c.Q) :
    PickRow.Chart c.leaf (fieldWidth c) := by
  obtain ⟨hb,ht⟩ := LevelBits.inputWidth_le_iff.mp (le_refl (LevelBits.inputWidth c.A c.t))
  exact chart_of_widths full hb ht hq (CenterBits.fits_iff.mpr le_rfl)

/-- The tighter additive output bound charges the suffix width just once.
It holds at the physical destination on this actual execution. -/
theorem Execution.lifted (e : Execution P s y z u' v c a p dst H Y rev)
    (hn : 0 < c.nOrig) (hy : c.leaf.Small Y) (fields : PickRow.Chart c.leaf H)
    (j : Fin (15*d+r)) :
    bits (v.mem (dst+j.val)) ≤ Y + LevelBits.liftGrowth (15*d+r) H c.J c.leaf.p := by
  have cert := LevelBits.integer_of_fields fields (y := c.leaf.problem.y)
    (hy c.leaf.batch.index) (c.precision_pos hn) c.leaf.problem.tape
  have vec : (fun l : Fin (15*d+r) => z.mem (a.vec+l.val)) = c.leaf.problem.answer :=
    funext (CenterRAM.coord_fields.mp e.reader.result.result.words)
  have eq := c.read_eq e.reader.result
  rw [vec] at eq
  rw [e.result.all]
  change bits (c.reader.read c.M c.tape j) ≤ _
  rw [← eq]
  exact cert.lifted j

/-- Specialization with no supplied numeric field assumptions. The key
is arbitrary and the level variance is the actual rescaling of Q. -/
theorem from_input (b : Layout c a p dst) (full : LinearIndependent ℚ c.A.col)
    (hq : 0 < c.Q) (hn : 0 < c.nOrig) (h : Input c a p dst s.mem) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered text) s.pc)) :
    let H := fieldWidth c
    let Y := childWidth c
    ∃ y z u v rev, Execution P s y z u v c a p dst H Y rev ∧
      ∀ j : Fin (15*d+r), v.mem (dst+j.val) = c.reader.read c.M c.tape j ∧
        bits (v.mem (dst+j.val)) ≤ Y + LevelBits.liftGrowth (15*d+r) H c.J c.leaf.p := by
  have small := childWidth_iff.mp (le_refl (childWidth c))
  have fields := chart full hq
  obtain ⟨y,z,u,v,rev,e⟩ := placed b hq hn small fields h live code
  exact ⟨y,z,u,v,rev,e,fun j => ⟨e.result.all j,e.lifted hn small fields j⟩⟩

theorem fresh_from_input {q : Request d r D k} (b : FreshLayout q a p dst)
    (full : LinearIndependent ℚ q.A.col) (hq : 0 < q.Q) (hn : 0 < q.nOrig)
    (h : FreshInput q a p dst s.mem) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered freshText) s.pc)) :
    ∃ ret rev, FreshExecution P s q a p dst (fieldWidth q.base) (childWidth q.base) ret rev :=
  fresh_placed b hq hn (childWidth_iff.mp le_rfl) (chart full hq) h live code

/-- The row-major cache output of ShearRAM and the variance pairs in
ascending order give exactly the two arrays consumed by the reader. -/
theorem cache_arrays (full : LinearIndependent ℚ c.A.col) :
    let C := LevelReuse.prepare c.A c.t
    c.leaf.problem.rows = LevelReuse.rows C c.M c.J c.hk ∧
    c.leaf.problem.widths =
      (List.ofFn fun i => qw (LevelReuse.widths C c.M c.J c.hk c.variance i)).flatten := by
  intro C
  constructor
  · unfold ReverseRAM.Problem.rows LevelReuse.rows
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    rw [c.leaf.problem.row_eq]
    exact (LevelReuse.words_eq c.M c.J c.t full _).symm
  · rw [show C = LevelReuse.prepare c.A c.t from rfl,LevelReuse.widths_eq c.M c.J c.t full]
    rfl

/-- Unlike the minimal input contract, this interface explicitly keeps
the complete high projection cache in addition to the sheared rows. -/
structure CacheLayout (c : Prepared d r D k) (a : Bases) (q : ShearRAM.Pointers) (dst : ℕ) : Prop
    extends Layout c a q.matrix dst where
  lines : Protected a dst (15*d+r) q.line ((15*d+r)*(15*d+r))
  targets : Protected a dst (15*d+r) q.target (15*d+r)

theorem Execution.cache {q : ShearRAM.Pointers}
    (e : Execution P s y z u' v c a q.matrix dst H Y rev) (b : CacheLayout c a q dst)
    (old : ShearRAM.CacheAt q (LevelReuse.prepare c.A c.t) (Shear.T c.M c.J) s.mem)
    (full : LinearIndependent ℚ c.A.col) {j : ℕ} (hj : j ≤ fuel c rev)
    {w : State} (hw : w ∈ (run P j s).support) :
    let C := LevelReuse.prepare c.A c.t
    ShearRAM.CacheAt q C (Shear.T c.M c.J) w.mem ∧
    WordsAt w.mem a.rows (LevelReuse.rows C c.M c.J c.hk) ∧
    WordsAt w.mem a.qs
      (List.ofFn fun i => qw (LevelReuse.widths C c.M c.J c.hk c.variance i)).flatten ∧
    Pilot.B.Tagged w.mem a.src (List.ofFn c.tape) := by
  intro C
  have r := (e.preserved j hj w hw).1
  obtain ⟨rows,pairs⟩ := cache_arrays full
  exact ⟨cache_frame b.toLayout b.lines b.targets (e.paid.during hj hw) old,
    rows ▸ r.shared.rows,pairs ▸ r.shared.widths,r.tape⟩

#print axioms fieldWidth
#print axioms childWidth
#print axioms childWidth_iff
#print axioms chart
#print axioms Execution.lifted
#print axioms from_input
#print axioms fresh_from_input
#print axioms cache_arrays
#print axioms Execution.cache

end CVPRelease.EndLeaf
