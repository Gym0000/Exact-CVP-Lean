import ExactCVP.ReleaseSpineBudgetReader

/-!
# Additive growth and adaptive requests on one shared history

The zip matches an edge with the particular child it reads. A sample
may have no rows at all. The history still contains an entry for it.
-/

namespace CVPRelease.SpineBudget

open CVPBase (gsLengthSq)
open Spine (Frame Trace)
open SpineLaw (Agreement edges confidence joint History Table Rows top terminal read
  erase kernel marks depth)
open ForestCost (total rows)
open RationalChart (projectOff)
open RecPlan (fair)
open ForestBound (Fits)

variable {p n L Y l i d : ℕ} {A : Spec.Basis p n} {t : Fin p → ℚ} {q margin : ℚ}
    {fs back : List (Frame n)} {f g : Frame n} {h : History} {z ys : Table}

/-- An entrywise statement on the stored, untyped coefficient words. -/
def Signed (Y : ℕ) (z : Table) : Prop :=
  ∀ row ∈ z, ∀ a ∈ row, a.natAbs.size ≤ Y

theorem Signed.mono {U : ℕ} (hz : Signed Y z) (le : Y ≤ U) : Signed U z :=
  fun row hr a ha => (hz row hr a ha).trans le

theorem Signed.read (hz : Signed Y z) (l : ℕ) : ∀ y ∈ read l z, Fits Y y := by
  intro y hy
  obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hy
  apply ForestBound.fits_iff_size.mpr
  intro j
  unfold SpineLaw.decodeRow
  split
  · exact hz row hr _ (List.getElem_mem _)
  · exact Nat.zero_le _

theorem signed_erase {xs : Rows l} (hx : ∀ y ∈ xs, Fits Y y) : Signed Y (erase xs) := by
  intro row hr a ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
  exact (hx y hy).size j

def FrameFields (A : Spec.Basis p n) (t : Fin p → ℚ) (L : ℕ) (g : Frame n) : Prop :=
  Fields n L (Projector.image A g.start) (projectOff A g.start t)
    g.variance g.result.index (depth n g.result.index + 1)

/-- Conversion from the field bounds *before* any tables are drawn. -/
theorem frame_fields (hp : p ≤ L) (input : InputBounds.TableInput A t q margin L)
    (law : Agreement A t q (confidence n) back) (hg : g ∈ back.reverse) :
    FrameFields A t L g := by
  rw [law.records, List.reverse_reverse,
    ← show Projector.squares A = gsLengthSq A from funext (Projector.squares_eq A)] at hg
  have cert := input.plan.frames g hg
  obtain ⟨hb,ht⟩ := cert.projection.inputs
  exact ⟨hp,cert.context.budget,Projector.image_independent A input.independent g.start,
    hb,ht,cert.context.positive,(cert.windows _ cert.index).1,level_le cert.index⟩

theorem initial_fields (hp : p ≤ L) (input : InputBounds.TableInput A t q margin L) :
    Fields n L A t q (Projector.step A q n).index (depth n (Projector.step A q n).index + 1) := by
  have first := input.plan.frames _ (List.mem_of_mem_head?
    (show Spine.call (Projector.squares A) 0 q n ∈
      (Spine.plan (Projector.squares A) q n).head? from Spine.head_plan ..))
  have hi := first.index
  have win := (first.windows _ first.index).1
  rw [Spine.initial_result] at hi win
  exact ⟨hp,le_rfl,input.independent,input.basis,input.target.fields,input.scale.positive,
    win,level_le hi⟩

/-- Exact tape size at the conditional call, including all routing. -/
def auxTape (A : Spec.Basis p n) (t : Fin p → ℚ) (g : Frame n) (z : Table) :=
  let reader := marks (Projector.image A g.start) (projectOff A g.start t)
    g.variance n g.result z
  TableRows.tapeBits g.cols (depth n g.result.index) (Regime.pad n) reader.bits
    (Cover.repetitions g.cols (Regime.pad n) (confidence n))

/-- In chronological order the head is the original forest's input.
The remaining tables are paired one-to-one with the reversed edge list. -/
def auxBits (A : Spec.Basis p n) (t : Fin p → ℚ) (back : List (Frame n)) (h : History) :=
  total (fun e => auxTape A t e.1.2 e.2) ((edges back).reverse.zip h.tail)

theorem auxBits_step (A : Spec.Basis p n) (t : Fin p → ℚ) (f g : Frame n)
    (fs : List (Frame n)) (y z : Table) (h : History) :
    auxBits A t (f :: g :: fs).reverse (y :: z :: h) =
      auxTape A t g z + auxBits A t (g :: fs).reverse (z :: h) := by
  rw [auxBits,edge_step,List.reverse_append]
  rfl

theorem recorded_tape {M : Type → Type} [Monad M] (bits : RecPlan.SupplyBits M)
    (A : Spec.Basis p n) (t : Fin p → ℚ) (f g : Frame n) (z : Table) :
    let B := Projector.image A g.start
    let y := projectOff A g.start t
    let r := marks B y g.variance n g.result z
    SpineLaw.recorded bits A t (confidence n) f g z =
      TableRows.buildAt B y (SpineLaw.goalSq f) n (depth n g.result.index)
        (Regime.pad n) (confidence n) r.sample <$> bits (auxTape A t g z) := rfl

theorem mark_bound (fields : FrameFields A t L g)
    (len : z.length ≤ rows n (confidence n) g.remaining) (fit : Signed Y z) :
    let reader := marks (Projector.image A g.start) (projectOff A g.start t)
      g.variance n g.result z
    reader.bits ≤ markLimit n L ∧ ∀ x, Fits (Y + increment n L) (reader.sample x) := by
  rw [g.remaining_eq] at len
  exact aux_reader p g.cols n L _ g.cut g.cut_le _ _ _ _ Y (read (g.cols-g.cut) z) fields
    (by rw [SpineLaw.read,List.length_map]; exact len) (fit.read _)

theorem emit_bounds (fields : FrameFields A t L g)
    (len : z.length ≤ rows n (confidence n) g.remaining) (fit : Signed Y z) (f : Frame n) :
    auxTape A t g z ≤ rows n (confidence n) g.cols * tapeUnit n L ∧
    ∀ ys ∈ (kernel fair A t (confidence n) f g z).support, Signed (Y + increment n L) ys := by
  obtain ⟨bound,sample⟩ := mark_bound fields len fit
  constructor
  · rw [auxTape,TableRows.tapeBits_eq, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.add_le_add bound
      (ForestCost.route_mono (show depth n g.result.index+1 ≤ levelLimit n from
        Fields.level fields))).trans (Nat.le_add_left ..))
  · intro ys hy
    obtain ⟨u,hu,rfl⟩ := SpineLaw.kernel_support hy
    simp only [SpineLaw.recorded,SpineLaw.issue,PMF.monad_map_eq_map] at hu
    obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hu
    exact signed_erase (ForestBound.buildAt _ _ _ _ _ _ _ sample x)

/-- All arithmetic conclusions use the same joint outcome. The induction
adds one width increment, and adds the actual tape length of one forest. -/
theorem trace_bounds (tr : Trace (gsLengthSq A) n fs)
    (fields : ∀ g ∈ fs, FrameFields A t L g)
    (mem : h ∈ (joint fair A t (confidence n) fs.reverse).support) :
    ∀ {f : Frame n}, fs.head? = some f →
      (top h).length ≤ rows n (confidence n) f.remaining ∧
      Signed (f.remaining * increment n L) (top h) ∧
      (∀ z ∈ h, Signed (f.remaining * increment n L) z) ∧
      auxBits A t fs.reverse h ≤
        total (fun e => rows n (confidence n) e.2.cols) (edges fs.reverse) * tapeUnit n L := by
  induction tr generalizing h with
  | @last g _ _ =>
    intro f hd
    obtain rfl : g = f := Option.some.inj hd
    obtain rfl : h = [terminal] := (PMF.mem_support_pure_iff ..).mp mem
    have fit : Signed (g.remaining * increment n L) terminal := by simp [Signed,terminal]
    exact ⟨ForestCost.rows_pos ..,fit,by simpa only [List.mem_singleton,forall_eq] using fit,
      Nat.zero_le _⟩
  | @more f g gs _ link tr ih =>
    intro a hd
    obtain rfl : f = a := Option.some.inj hd
    rw [SpineLaw.joint_bind] at mem
    obtain ⟨rest,hr,hz⟩ := (PMF.mem_support_bind_iff ..).mp mem
    obtain ⟨z,hz',rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨len,fit,all,cap⟩ := ih (fun u hu => fields u (List.mem_cons_of_mem _ hu)) hr rfl
    obtain ⟨tape,sample⟩ := emit_bounds (fields g (by simp)) len fit f
    have step : g.remaining * increment n L + increment n L ≤ f.remaining * increment n L := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ link.rank_drop
    have here := (sample z hz').mono step
    refine ⟨(kernel_rows hz').trans_eq (congrArg (rows n (confidence n)) link.cols), here, ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact here
      · exact (all u hu).mono ((Nat.le_add_right ..).trans step)
    · cases rest with
      | nil => have := (SpineLaw.joint_shape tr hr).2; contradiction
      | cons y tail =>
        rw [auxBits_step, edge_step, total_append, ForestCost.total_cons, ForestCost.total,
          Nat.add_zero, Nat.add_mul, Nat.add_comm (auxTape ..)]
        exact Nat.add_le_add cap tape

theorem tape_bounds (law : Agreement A t q (confidence n) back)
    (ok : GridSolve.allowed A d q = true)
    (fields : ∀ g ∈ back.reverse, FrameFields A t L g)
    (mem : h ∈ (joint fair A t (confidence n) back).support) :
    Signed (residual n d * increment n L) (top h) ∧
    (∀ z ∈ h, Signed (residual n d * increment n L) z) ∧
    auxBits A t back h ≤ recordLimit n d * tapeUnit n L := by
  have hm := mem
  rw [← List.reverse_reverse back] at hm
  obtain ⟨_,head,all,tape⟩ := trace_bounds law.trace fields hm (initial law)
  rw [List.reverse_reverse] at tape
  have le := Nat.mul_le_mul_right (increment n L) ((first_remaining A q).trans_le (filter_cut ok).2.2)
  exact ⟨head.mono le,fun z hz => (all z hz).mono le,
    tape.trans (Nat.mul_le_mul_right _ (records_le law ok))⟩

end CVPRelease.SpineBudget
