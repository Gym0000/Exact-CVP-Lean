import ExactCVP.ReleaseSpineLawSuffix

/-!
# One conditional table

The two arguments of an edge are in chronological order. The later frame
provides the data for the reader. Only the selection threshold comes from
the earlier frame. The conditional law is for one entire ordered table.
-/

namespace CVPRelease.SpineLaw

open CVPBase (gsLengthSq)
open RationalChart (projectOff)
open Spine (Frame Follows Context)
open Projector (Problem)
open RecPlan (fair)

open GDD.Prob (iidList)
open ForestArgs (emitArgs)

variable {p n l b a : ℕ} {A : Spec.Basis p n} {t : Fin p → ℚ}
  {f g : Frame n} {M : Type → Type} [Monad M]

/-- Confidence passed by the public list driver to the recursive builder. -/
def confidence (n : ℕ) := 6 + Regime.logarithm n

def depth (n i : ℕ) := 24 * Regime.logarithm n * i - 1

/-- Use the recorded result directly. No second window search is needed. -/
def marks (B : Spec.Basis p l) (y : Fin p → ℚ) (v : ℚ) (n : ℕ)
    (z : Next.Result l) (child : Table) : AuxReader.Mark l :=
  AuxReader.erase p l B z.cut.val (Nat.le_of_lt_succ z.cut.isLt) y v n z.index
    (depth n z.index + 1) (read (l - z.cut.val) child)

/-- One call with its data-dependent tape length, even for an empty child. -/
def issue (bits : RecPlan.SupplyBits M) (B : Spec.Basis p l) (y : Fin p → ℚ)
    (v target : ℚ) (n b : ℕ) (z : Next.Result l) (child : Table) : M (Rows l) :=
  let r := marks B y v n z child
  let j := depth n z.index
  let w := Regime.pad n
  let R := Cover.repetitions l w b
  TableRows.buildAt B y target n j w b r.sample <$>
    bits (TableRows.tapeBits l j w r.bits R)

/-- The current record is read first on a backward traversal. -/
def recorded (bits : RecPlan.SupplyBits M) (A : Spec.Basis p n) (t : Fin p → ℚ)
    (b : ℕ) (prev cur : Frame n) (child : Table) : M (Rows cur.cols) :=
  issue bits (Projector.image A cur.start) (projectOff A cur.start t) cur.variance
    (goalSq prev) n b cur.result child

def kernel (bits : RecPlan.SupplyBits M) (A : Spec.Basis p n) (t : Fin p → ℚ)
    (b : ℕ) (prev cur : Frame n) (child : Table) : M Table :=
  erase <$> recorded bits A t b prev cur child

/-- The original typed continuation, viewed through row erasure. -/
def invoke (bits : RecPlan.SupplyBits M) (n b : ℕ) (v target : ℚ)
    (D : Problem p) (child : Table) : M Table :=
  erase <$> RecPlan.emit bits D.basis D.target v target n b
    (read (D.cols - (Projector.step D.basis v n).cut.val) child)

variable (bits : RecPlan.SupplyBits M)

theorem recorded_eq (ctx : Context (gsLengthSq A) n g) (t : Fin p → ℚ)
    (b : ℕ) (f : Frame n) (child : Table) :
    recorded bits A t b f g child =
      RecPlan.emit bits (Projector.image A g.start) (projectOff A g.start t) g.variance
        (Pick.qSq f.variance n f.result.index) n b
        (read (g.cols - (Projector.step (Projector.image A g.start) g.variance n).cut.val) child) := by
  rw [recorded, ← step_eq ctx]
  rfl

theorem recorded_typed (ctx : Context (gsLengthSq A) n g) (t : Fin p → ℚ)
    (b : ℕ) (f : Frame n) (child : Rows g.remaining) :
    recorded bits A t b f g (erase child) =
      RecPlan.emit bits (Projector.image A g.start) (projectOff A g.start t) g.variance
        (goalSq f) n b (reindex (child_rank ctx) child) := by
  rw [recorded_eq bits ctx, read_reindex (child_rank ctx), read_erase]
  rfl

theorem kernel_eq (ctx : Context (gsLengthSq A) n g) (t : Fin p → ℚ)
    (b : ℕ) (f : Frame n) :
    kernel bits A t b f g = invoke bits n b g.variance (goalSq f) (atFrame A t g) := by
  funext child
  rw [kernel, recorded_eq bits ctx]
  rfl

/-- One can call the very same continuation on the local projection
of the previous matrix. There is no rank comparison in this equality. -/
theorem kernel_local (cf : Context (gsLengthSq A) n f) (cg : Context (gsLengthSq A) n g)
    (edge : Follows f g) (t : Fin p → ℚ) (b : ℕ) :
    kernel bits A t b f g =
      invoke bits n b g.variance (goalSq f)
        ((atFrame A t f).cut (Projector.step (atFrame A t f).basis f.variance n).cut.val) := by
  rw [next_step cf edge, kernel_eq bits cg]

theorem index_bounds (ctx : Context (gsLengthSq A) n g) (hn : 0 < n) :
    0 < g.result.index ∧ g.result.index ≤ (Regime.logarithm n)^3 ∧
    depth n g.result.index + 1 = 24 * Regime.logarithm n * g.result.index := by
  rw [← step_eq ctx]
  obtain ⟨lo, hi⟩ := ForestArgs.chosen_index (Projector.image A g.start) g.variance hn
  refine ⟨lo, hi, ?_⟩
  exact (RecPlan.order n hn lo).trans (by rw [Regime.logarithm_eq])

theorem header_eq {m : ForestArgs.Mem} (ctx : Context (gsLengthSq A) n g)
    (h : ForestArgs.Live (emitArgs n g.cols g.result.index a) m)
    (t : Fin p → ℚ) (f : Frame n) (child : Table) :
    recorded bits A t (confidence n) f g child =
      ForestArgs.emitFrom bits m (Projector.image A g.start) (projectOff A g.start t)
        g.variance (goalSq f) n
        (read (g.cols - (Projector.step (Projector.image A g.start) g.variance n).cut.val) child) := by
  rw [recorded_eq bits ctx]
  rw [← step_eq ctx] at h
  exact ForestArgs.auxiliary_emit bits _ _ _ _ h _

/-- Conditional on the single supplied child list, the trees have the
projected forest law. They share the same mark reader. Global selection
takes place once, after concatenation in order. -/
theorem recorded_forest (A : Spec.Basis p n) (t : Fin p → ℚ) (b : ℕ)
    (f g : Frame n) (child : Table) :
    let B := Projector.image A g.start
    let y := projectOff A g.start t
    let r := marks B y g.variance n g.result child
    let j := depth n g.result.index
    let w := Regime.pad n
    recorded fair A t b f g child =
      (iidList (ProjectForest.one j w r.sample) (Cover.repetitions g.cols w b)).map
        (fun trees => TableRows.select (TableRows.score B y)
          (TableRows.margin n (Pick.qSq f.variance n f.result.index)) trees.flatten) := by
  intro B y r j w
  exact ProjectForest.build B y (goalSq f) n j w b r.sample

theorem kernel_support {child xs : Table} (h : xs ∈ (kernel fair A t b f g child).support) :
    ∃ ys ∈ (recorded fair A t b f g child).support, erase ys = xs :=
  (PMF.mem_support_map_iff ..).mp h

theorem kernel_width {child xs : Table} (h : xs ∈ (kernel fair A t b f g child).support) :
    Width g.cols xs := by
  obtain ⟨ys, _, rfl⟩ := kernel_support h
  exact width_erase ys

theorem kernel_fits {m : ForestArgs.Mem} (ctx : Context (gsLengthSq A) n g)
    (h : ForestArgs.Header (emitArgs n g.cols g.result.index a) m)
    {child xs : Table} (mem : xs ∈ (kernel fair A t (confidence n) f g child).support) :
    xs.length ≤ (m 119).toNat * (m 116).toNat ∧
      (m 118).toNat + xs.flatten.length ≤ (m 113).toNat := by
  obtain ⟨ys, hy, rfl⟩ := kernel_support mem
  rw [recorded_eq fair ctx] at hy
  rw [← step_eq ctx] at h
  rw [flatten_erase, show (erase ys).length = ys.length from List.length_map _]
  exact ForestArgs.emit_fits _ _ _ _ h _ hy

#print axioms confidence
#print axioms depth
#print axioms marks
#print axioms issue
#print axioms recorded
#print axioms kernel
#print axioms invoke
#print axioms recorded_eq
#print axioms kernel_eq
#print axioms kernel_width
#print axioms kernel_support
#print axioms recorded_typed
#print axioms kernel_local
#print axioms index_bounds
#print axioms header_eq
#print axioms recorded_forest
#print axioms kernel_fits

end CVPRelease.SpineLaw
