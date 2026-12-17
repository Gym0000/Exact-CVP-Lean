import ExactCVP.ReleaseRectSetupPairs
import ExactCVP.ReleaseRectSetupInitial

/-!
# Reuse of the actual group and slice producer's arrays

The code boundary remains after the two independent representative passes.
This layout places their ID words and row images consecutively, starting
at the producer's returned frontier. It reuses the other-list images,
the original coefficient arrays, and the shift in place.
-/
namespace CVPRelease.RectSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)
open CVP.Parameters renaming block → exponent

open GroupBuild (Sources plan sliceSpace Selected groups)
open GroupSlice (records)
open Twice (selectPairs)
open TileRows (chosen)
open Spec (Coeff)
open RecoverRows (Arrays)

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
variable {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}

variable {r j : ℕ} {x : Sources} {ids : LabelMaterial.Pairs r q} {z : Memory}

/-- Optional consecutive layout. The two lengths need not be equal. -/
def groupBank (x : Sources) (r c d n a b : ℕ) : Bank :=
  let l := plan x r c d n
  let mid := l.next + sliceSpace r d
  let diff := mid + a*2
  let first := diff + b*2
  let second := first + a*d
  ⟨x.rows, mid, diff, x.other, x.shift, first, second, l.right.out, second + b*d⟩

/-- Only the three original arrays still needed by this launch require
the stronger lower bound for reuse. -/
structure High (x : Sources) : Prop where
  rows : 265 ≤ x.rows
  other : 265 ≤ x.other
  shift : 265 ≤ x.shift

theorem High.of_wire {sch : CVP.Parameters.Schedule} (large : CVP.Parameters.Large sch n)
    (A : Spec.Basis d n) (v : Fin d → ℚ) (ind : LinearIndependent ℚ A.col)
    (rows : (Spec.cvpBits A v).length < x.rows)
    (other : (Spec.cvpBits A v).length < x.other)
    (shift : (Spec.cvpBits A v).length < x.shift) : High x :=
  let hi := initial_high A v ind large
  ⟨hi.trans rows, hi.trans other, hi.trans shift⟩

theorem group_layout (high : High x) (g : GroupBuild.Space x q r c d n) (a b : ℕ) :
    Space (groupBank x r c d n a b) n a b c d q := by
  have hx := high.rows
  have hy := high.other
  have hs := high.shift
  have xr := g.rows.bound
  have yr := g.other.bound
  have sr := g.shift.bound
  have base : x.d ≤ (plan x r c d n).right.out := by simp only [plan]; omega
  have endZ : (plan x r c d n).right.out + c*d ≤ (plan x r c d n).next := by
    simp only [plan]
    omega
  constructor
  case separate => exact apart_disjoint (.inl le_rfl)
  all_goals constructor <;> simp only [groupBank] <;> omega

/-- This witness uses exactly the group indexed by the physical request.
Positivity follows from the real extraction, even with repeated pairs. -/
theorem selected_pos {A : Split.IntTable q n} {Y : Split.IntTable c n}
    {hj : j < groups A ids} (e : Selected W x C A Y h ids j hj m z) :
    0 < (selectPairs (records A ids) ((chosen (records A ids))[j]'hj)).length := by
  obtain ⟨_, _, _, _, _, _, _, taken⟩ := e
  exact taken.output.positive

/-- The selected memory supplies four arrays and the true slice frontier.
The subsequent representative passes need only preserve the old region. -/
theorem group_arrays (g : GroupBuild.Space x q r c d n)
    {hj : j < groups D.X ids} (e : Selected W x C D.X R.other h ids j hj m z) :
    let l := plan x r c d n
    z 249 = ((l.next + sliceSpace r d : ℕ) : ℤ) ∧
    Edge.TableAt z x.rows D.X ∧ Edge.TableAt z x.other R.other ∧
    Edge.RowAt z x.shift h ∧ Edge.TableAt z l.right.out (R.vRows C h) := by
  obtain ⟨v, _, _, _, _, built, _, taken⟩ := e
  have keep (base len : ℕ) (loc : GroupBuild.Below x.d base len)
      (i : ℕ) (hi : i ∈ rg base len) : z i = v i := by
    rw [mem_rg] at hi
    have := loc.high
    have := loc.bound
    apply taken.prior i (by omega)
    rw [GroupBuild.plan_end]
    omega
  exact ⟨taken.next, RecoverRows.table_keep built.input.rows (keep _ _ g.rows),
    RecoverRows.table_keep built.input.other (keep _ _ g.other),
    fun i => (keep _ _ g.shift _ (by rw [mem_rg]; omega)).trans (built.input.shift i),
    taken.other⟩

/-- No hypothesis about the seven descriptor words or any search scratch.
The ID and image premises describe only the results of keeping representatives. -/
theorem from_group (high : High x) (g : GroupBuild.Space x q r c d n)
    {hj : j < groups D.X ids} (e : Selected W x C D.X R.other h ids j hj m z)
    (rep : RecoverRows.Represents D R)
    (old : ∀ i, 265 ≤ i → i < (plan x r c d n).next → u i = z i) :
    let loc := groupBank x r c d n a b
    Ports loc n a b c d u → Guest.Clean loc.free u →
    RecoverRows.IDs u loc.mid D.mid → RecoverRows.IDs u loc.diff D.diff →
    Edge.TableAt u loc.x (R.wRows C h) → Edge.TableAt u loc.y (R.zRows C) →
    Raw loc C D R h u := by
  intro loc port clear left right xs ys
  have space := group_layout high g a b
  obtain ⟨_, coeff, other, shift, zs⟩ := group_arrays (R := R) (D := D) g e
  have prior : x.d ≤ (plan x r c d n).next := by
    rw [GroupBuild.plan_end]
    exact Nat.le_add_right ..
  have keep (base len : ℕ) (lo : 265 ≤ base) (up : base+len ≤ (plan x r c d n).next)
      (i : ℕ) (hi : i ∈ rg base len) : u i = z i := by
    rw [mem_rg] at hi
    exact old i (by omega) (by omega)
  have zEnd : (plan x r c d n).right.out + c*d ≤ (plan x r c d n).next := by
    simp only [plan]
    omega
  exact ⟨space, port, rep,
    ⟨RecoverRows.table_keep coeff (keep _ _ high.rows (g.rows.bound.trans prior)),
      left, right, RecoverRows.table_keep other (keep _ _ high.other (g.other.bound.trans prior)),
      fun i => (keep _ _ high.shift (g.shift.bound.trans prior) _ (by simp only [mem_rg, loc, groupBank]; omega)).trans
        (shift i), xs, ys, RecoverRows.table_keep zs (keep _ _ space.z.high zEnd)⟩, clear⟩

#print axioms groupBank
#print axioms High.of_wire
#print axioms group_layout
#print axioms selected_pos
#print axioms group_arrays
#print axioms from_group

end CVPRelease.RectSetup
