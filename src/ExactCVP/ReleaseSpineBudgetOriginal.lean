import ExactCVP.ReleaseSpineBudgetTape

/-!
# Original forest and all-history bit bounds

The shear matrix is drawn once per repetition. The suffix is captured
once per call and never charged once per record. All rates use the
original CVP wire length, including on shifted targets.
-/

namespace CVPRelease.SpineBudget

open Spine (Frame)
open SpineLaw (Agreement confidence joint History Table Rows top read rank depth)
open ForestBound (Fits)
open RecPlan (fair)

variable {p n d m a L Y : ℕ}

/-- Exact, child-dependent width of the public mark sampler at the
runtime split. The rank equality is available from the filter. -/
def rootMark (eq : 15*d+m = n) (A : Spec.Basis p n) (t : Fin p → ℚ) (q : ℚ) (z : Table) : ℕ := by
  subst n
  let n := 15*d+m
  let step := Projector.step A q n
  exact (SeriesRows.prepare A (Nat.le_of_lt_succ step.cut.isLt) t q n step.index
    (depth n step.index + 1) (read (rank A q) z)).count

def rootTape (eq : 15*d+m = n) (A : Spec.Basis p n) (t : Fin p → ℚ) (q : ℚ) (z : Table) :=
  Front.totalBits d m n (depth n (Projector.step A q n).index) (Regime.pad n)
    (rootMark eq A t q z) (ForestInput.count n 4)

def requestBits (eq : 15*d+m = n) (A : Spec.Basis p n) (t : Fin p → ℚ) (q : ℚ)
    (back : List (Frame n)) (h : History) :=
  auxBits A t back h + rootTape eq A t q (top h)

variable {A : Spec.Basis p n} {t : Fin p → ℚ} {q margin : ℚ}
    {back : List (Frame n)} {h : History} {z : Table} {zs : Rows n}

/-- The actual bit supplier receives this length, regardless of the
outcome of selection or the number of records inspected. -/
theorem root_tape (eq : 15*d+m = n) (A : Spec.Basis p n) (t : Fin p → ℚ) (q : ℚ)
    (a : ℕ) (z : Table) :
    ∃ run : Front.Bits (rootTape eq A t q z) → Rows n,
      ∀ (M : Type → Type) [Monad M] (bits : RecPlan.SupplyBits M),
        root bits eq A t q a z = run <$> bits (rootTape eq A t q z) := by
  subst n
  let n := 15*d+m
  let step := Projector.step A q n
  let j := depth n step.index
  let reader := SeriesRows.prepare A (Nat.le_of_lt_succ step.cut.isLt) t q n step.index
    (j+1) (read (rank A q) z)
  exact ⟨Front.execute Shear.splitCoeffs Shear.splitIndex j a (Regime.pad n)
    (ForestInput.count n 4) reader.read, fun _ _ _ => rfl⟩

theorem root_tape_header (eq : 15*d+m = n) {mem : ForestArgs.Mem} {addr : ℕ}
    (hdr : ForestArgs.Header (original A q d a addr) mem) (z : Table) :
    ForestArgs.tapeSize mem (rootMark eq A t q z) = rootTape eq A t q z := by
  subst n
  exact ForestArgs.list_tape hdr _

theorem aux_tape_header {f : Frame n} {mem : ForestArgs.Mem} {addr : ℕ}
    (hdr : ForestArgs.Header (ForestArgs.emitArgs n f.cols f.result.index addr) mem)
    (A : Spec.Basis p n) (t : Fin p → ℚ) (z : Table) :
    let reader := SpineLaw.marks (Projector.image A f.start) (RationalChart.projectOff A f.start t)
      f.variance n f.result z
    ForestArgs.tapeSize mem reader.bits = auxTape A t f z :=
  ForestArgs.emit_tape hdr _

theorem root_tape_le (eq : 15*d+m = n)
    (hw : rootMark eq A t q z ≤ markLimit n L)
    (hj : depth n (Projector.step A q n).index + 1 ≤ levelLimit n) (a : ℕ) :
    rootTape eq A t q z ≤ listVolume n d a * tapeUnit n L := by
  let K := 2^(n-d+4*Regime.pad n)
  let C := 2^(a+19*d+4*Regime.pad n)
  let U := markLimit n L + ForestCost.route (levelLimit n)
  have hmat : 15*d*m ≤ n*n := Nat.mul_le_mul (by omega) (by omega)
  have hrec := Nat.add_le_add hw (ForestCost.route_mono hj)
  have hsum : 15*d*m + K * (rootMark eq A t q z +
      ForestCost.route (depth n (Projector.step A q n).index + 1)) ≤ (K+C+1) * tapeUnit n L := by
    calc
      _ ≤ n*n + K*U := Nat.add_le_add hmat (Nat.mul_le_mul_left _ hrec)
      _ ≤ (K+C+1) * (n*n+U) := by
        rw [Nat.mul_add (K+C+1) (n*n) U]
        exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
          (Nat.mul_le_mul_right _ ((Nat.le_add_right K C).trans (Nat.le_succ _)))
  rw [rootTape, Front.totalBits_eq, listVolume_eq]
  have paid := Nat.mul_le_mul_left (ForestInput.count n 4) hsum
  rw [← Nat.mul_assoc (ForestInput.count n 4) (K+C+1), Nat.mul_comm (ForestInput.count n 4) (K+C+1)] at paid
  exact paid

theorem root_bounds (eq : 15*d+m = n)
    (fields : Fields n L A t q (Projector.step A q n).index (depth n (Projector.step A q n).index+1))
    (size : TableSize n (confidence n) (rank A q) z) (fit : Signed Y z) (a : ℕ) :
    rootMark eq A t q z ≤ markLimit n L ∧
    rootTape eq A t q z ≤ listVolume n d a * tapeUnit n L ∧
    ∀ xs ∈ (root fair eq A t q a z).support, ∀ y ∈ xs, Fits (Y + increment n L) y := by
  subst n
  let n := 15*d+m
  let step := Projector.step A q n
  let hk := Nat.le_of_lt_succ step.cut.isLt
  let j := depth n step.index
  let reader := SeriesRows.prepare A hk t q n step.index (j+1) (read (rank A q) z)
  have prep := prepare fields hk (read (rank A q) z)
    ((List.length_map _).trans_le size.length) (fit.read _)
  have hw : rootMark (rfl : 15*d+m = n) A t q z ≤ markLimit n L := prep.1
  refine ⟨hw,root_tape_le rfl hw fields.level a,?_⟩
  intro xs mem
  change xs ∈ (Forest.forest A t q fair n a (ForestInput.count n 4) (read (rank A q) z)).support at mem
  simp only [Forest.forest, PMF.monad_map_eq_map] at mem
  obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
  exact (ForestBound.execute_bounds Shear.splitCoeffs Shear.splitIndex j a
    (Regime.pad n) (ForestInput.count n 4) reader.read prep.2 x).2.2

/-- Stored arithmetic widths and total random data of a *joint* run.
No width for a child table or any later projected input is assumed. -/
structure Arithmetic (A : Spec.Basis p n) (t : Fin p → ℚ) (q : ℚ) (a L : ℕ)
    (eq : 15*d+m = n) (back : List (Frame n)) (h : History) (zs : Rows n) : Prop where
  frames : ∀ g ∈ back.reverse, FrameFields A t L g
  children : ∀ z ∈ h, Signed (residual n d * increment n L) z
  parent : Signed (residual n d * increment n L) (top h)
  roots : ∀ y ∈ zs, Fits ((residual n d + 1) * increment n L) y
  signed : ∀ y ∈ zs, ∀ j, (y j).natAbs.size ≤ coefficients n L
  marks : rootMark eq A t q (top h) ≤ markLimit n L
  projected : auxBits A t back h ≤ recordLimit n d * tapeUnit n L
  original : rootTape eq A t q (top h) ≤ listVolume n d a * tapeUnit n L
  total : requestBits eq A t q back h ≤ budget n d a * tapeUnit n L

theorem arithmetic (hp : p ≤ L) (input : InputBounds.TableInput A t q margin L)
    (law : Agreement A t q (confidence n) back) (ok : GridSolve.allowed A d q = true)
    {eq : 15*d+m = n} (mem : (h,zs) ∈ (request fair eq A t q a back).support) :
    Arithmetic A t q a L eq back h zs := by
  obtain ⟨jointMem,rootMem⟩ := (request_iff eq).mp mem
  have frames : ∀ g ∈ back.reverse, FrameFields A t L g :=
    fun _ hg => frame_fields hp input law hg
  obtain ⟨head,all,aux⟩ := tape_bounds law ok frames jointMem
  obtain ⟨mark,main,roots⟩ := root_bounds eq (initial_fields hp input)
    (parent_table law jointMem).1 head a
  have data := roots zs rootMem
  rw [← Nat.succ_mul] at data
  refine ⟨frames,all,head,data,?_,mark,aux,main,?_⟩
  · exact fun y hy j => ((data y hy).size j).trans (Nat.mul_le_mul_right _
      (Nat.succ_le_succ (Nat.sub_le n (16*d))))
  · exact (Nat.add_le_add aux main).trans ((Nat.add_mul ..).symm.trans_le
      (Nat.mul_le_mul_right _ (by unfold budget; omega)))

end CVPRelease.SpineBudget
