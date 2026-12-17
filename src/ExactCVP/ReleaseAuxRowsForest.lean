import ExactCVP.ReleaseAuxRowsPlaced

/-! # Sharing the normalized chart across compatible reader headers -/

namespace CVPRelease.AuxRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber (Maps)
open EndLeaf (Request)
open GramRebase (Represents cache)
open ShearRAM (rowLen batchText batchTicks batchWrites)

open ForestLoop (Batch Header)
open FreshForest (Ports args Chart Shared)
open TreeHead (Durable Fit Valid ReadyRows keyed)

variable {d r m c j src F : ℕ} {D : ℤ} {X : GramCore.Data m (15*d+r)}
  {y : GramCore.Column m} {q : Request d r m c} {C : LevelReuse.Cache (15*d+r)}
  {u v : Memory} {P : Program} {s z : State}

/-- With an empty left rectangle the actual integer square is the
identity at every level, including the rank-zero square. -/
theorem shear_identity (hd : d = 0) (M : Maps (15*d) r) (J : ℕ) :
    Shear.T M J = 1 := by
  ext i j
  cases i using Fin.addCases with
  | left i => have := i.isLt; omega
  | right i =>
    cases j using Fin.addCases with
    | left j => have := j.isLt; omega
    | right j =>
      rw [Shear.T_right_right, Matrix.one_apply]
      simp [eq_comm]

/-- The row words depend only on the basis, target and cut. In particular
the children, variance, precision and future choice of map are unrestricted. -/
theorem same_rows (hd : d = 0) (x : Request d r m c)
    (basis : x.A = q.A) (target : x.t = q.t) :
    x.base.leaf.problem.rows = q.base.leaf.problem.rows := by
  have mat : x.base.leaf.problem.matrix = q.base.leaf.problem.matrix := by
    change RationalChart.levelMatrix x.A x.M x.J = RationalChart.levelMatrix q.A q.M q.J
    rw [RationalChart.levelMatrix, RationalChart.levelMatrix,
      shear_identity hd, shear_identity hd, basis]
  have point : x.base.leaf.problem.t = q.base.leaf.problem.t := target
  unfold ReverseRAM.Problem.rows
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
  rw [ReverseRAM.Problem.row_eq, ReverseRAM.Problem.row_eq, mat, point]

theorem Output.ready (out : Output q F v) (hd : d = 0) {a : TreeHead.Args}
    (base : a.rows = dst (15*d+r) F) (room : next (15*d+r) c F ≤ a.p) :
    ReadyRows a q v := by
  refine ⟨by rw [base]; exact room, fun M => ?_⟩
  rw [base, same_rows (q := q) hd (keyed q M) rfl rfl]
  exact out.rows

/-- A convenient quantifier order when the forest header is constructed
after the call. The new frontier can be advanced further by the caller. -/
def ForHeaders (q : Request d r m c) (F : ℕ) (v : Memory) : Prop :=
  ∀ (j k cap count base : ℕ) (b : Ports) (x : Request d r m c) (f : ℕ),
    x.A = q.A → x.t = q.t → b.rows = dst (15*d+r) F → next (15*d+r) c F ≤ f →
      Chart false ⟨d,r,j,k,cap,count,base⟩ b x f v

theorem Output.headers (out : Output q F v) (hd : d = 0) : ForHeaders q F v := by
  intro j k cap count base b x f A target location room
  change b.rows + c*(2+2*(15*d+r)) ≤ f ∧ WordsAt v b.rows x.base.leaf.problem.rows ∧ _
  rw [location, same_rows hd x A target]
  exact ⟨room, out.rows, .inr (.inl hd)⟩

section Forest
variable {t : Batch} {b : Ports} {f : ℕ} {x : Request t.d t.r m c}
  {B : LevelReuse.Cache t.n}

theorem Output.chart (out : Output x F v) (hd : t.d = 0)
    (base : b.rows = dst t.n F) (room : next t.n c F ≤ f) :
    Chart false t b x f v :=
  out.headers hd t.j t.k t.cap t.count t.base b x f rfl rfl base room

theorem Result.header (out : Result B x src F u v) (h : Header t F u) :
    Header t (next t.n c F) v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, out.free⟩
  all_goals rw [out.frame.regs _ (by decide) (by decide) (by decide) (by decide)]
  exact h.dim
  exact h.cols
  exact h.level
  exact h.arrivals
  exact h.limit

/-- These are the ordinary caller obligations for using the other resident
tables. They play no role in computing or pricing the rows. -/
structure Resident (t : Batch) (b : Ports) (x : Request t.d t.r m c)
    (src F : ℕ) (u : Memory) : Prop where
  valid : Valid (args t b t.base 0 0) x
  regs : Durable (args t {b with rows := src} F 0 0) x u
  high : 265 ≤ t.base
  sumsHigh : 256 < b.sums
  tableHigh : 256 < b.table
  qsHigh : 256 < b.qs
  sumsEnd : b.sums + x.xs.length ≤ F
  tableEnd : b.table + x.xs.length * (t.n-c) ≤ F
  qsEnd : b.qs + 2*c ≤ F
  sums : WordsAt u b.sums (LeafPorts.cumulative x)
  records : WordsAt u b.table (x.xs.flatMap vw)
  pairs : WordsAt u b.qs x.base.leaf.problem.widths

theorem Result.durable (out : Result B x src F u v)
    (regs : Durable (args t {b with rows := src} F 0 0) x u)
    (base : b.rows = dst t.n F) :
    Durable (args t b t.base 0 0) x v := by
  constructor
  · exact (out.frame.regs _ (by decide) (by decide) (by decide) (by decide)).trans regs.children
  · exact (out.frame.regs _ (by decide) (by decide) (by decide) (by decide)).trans regs.sums
  · exact (out.frame.regs _ (by decide) (by decide) (by decide) (by decide)).trans regs.table
  · exact (out.frame.regs _ (by decide) (by decide) (by decide) (by decide)).trans regs.rank
  · exact (out.frame.regs _ (by decide) (by decide) (by decide) (by decide)).trans regs.orig
  · change v 155 = b.rows
    rw [base]
    exact out.base
  · exact (out.frame.regs _ (by decide) (by decide) (by decide) (by decide)).trans regs.cut
  · exact (out.frame.regs _ (by decide) (by decide) (by decide) (by decide)).trans regs.pairs
  · exact (out.frame.regs _ (by decide) (by decide) (by decide) (by decide)).trans regs.stride

/-- The original variance pairs and stride suffice for the direct head
at every iteration of the forest. No table is copied a second time. -/
theorem Result.shared (out : Result B x src F u v) (hd : t.d = 0)
    (resident : Resident t b x src F u) (base : b.rows = dst t.n F)
    (room : next t.n c F ≤ t.base) : Shared false t b x v := by
  have low : F ≤ dst t.n F := by unfold dst; omega
  have grow := low.trans (dst_le.trans room)
  have fit : Fit (args t b t.base 0 0) x := by
    have hi := out.packed.front
    refine ⟨resident.high, resident.sumsHigh, resident.tableHigh, ?_, resident.qsHigh,
      resident.sumsEnd.trans grow, resident.tableEnd.trans grow, ?_, resident.qsEnd.trans grow⟩
    · change 256 < b.rows
      omega
    · change b.rows ≤ t.base
      rw [base]
      exact dst_le.trans room
  refine ⟨resident.valid, fit, out.durable resident.regs base,
    out.frame.words resident.sumsHigh ?_ resident.sums,
    out.frame.words resident.tableHigh ?_ resident.records,
    out.frame.words resident.qsHigh ?_ resident.pairs, out.chart hd base room⟩
  · rw [LeafPorts.cumulative, vw, List.length_ofFn]
    exact resident.sumsEnd
  · rw [PickRow.flat_length]
    exact resident.tableEnd
  · rw [ReverseRAM.Problem.widths_length]
    exact resident.qsEnd

end Forest

#print axioms shear_identity
#print axioms same_rows
#print axioms Output.ready
#print axioms Output.headers
#print axioms Output.chart
#print axioms Result.header
#print axioms Result.durable
#print axioms Result.shared

end CVPRelease.AuxRows
