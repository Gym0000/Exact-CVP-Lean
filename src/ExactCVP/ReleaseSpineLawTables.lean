import ExactCVP.ReleaseSpineLawArchive

/-!
# Simultaneous table laws and marginals

A history is in chronological order, even though the fold runs backwards.
Position i holds the outgoing table of frame i. It is the table used by
that frame, so the last position holds the rank-zero singleton.
-/

namespace CVPRelease.SpineLaw

open CVPBase (gsLengthSq)
open RationalChart (projectOff)
open Spine (Frame plan)
open RecPlan (fair)

open GDD.Prob (iidList)

variable {p n b l : ℕ} {A : Spec.Basis p n} {t : Fin p → ℚ} {v : ℚ}
  {f : Frame n} {fs pre post : List (Frame n)} {xs : Fin n → ℚ}

/-- The exact rank of the parent's child list. -/
def rank (A : Spec.Basis p n) (v : ℚ) := n - (Projector.step A v n).cut.val

def unpack (l : ℕ) (h : History) : Rows l × History := (read l (top h), h.tail)

theorem unpack_store : unpack l ∘ store (l := l) = id := by
  funext x
  change (read l (erase x.1), x.2) = x
  rw [read_erase]

theorem decode_map (μ : PMF (Rows l)) : (μ.map erase).map (read l) = μ := by
  rw [PMF.map_comp, show read l ∘ erase (l := l) = id from funext read_erase, PMF.map_id]

theorem plan_final (A : Spec.Basis p n) (t : Fin p → ℚ) (pos : 0 < v) (b : ℕ) :
    finalTable fair A t b (plan (gsLengthSq A) v n).reverse =
      (RecPlan.build fair n b A t v).map erase := by
  rw [← top_joint]
  exact plan_top fair A t pos b

theorem plan_typed (A : Spec.Basis p n) (t : Fin p → ℚ) (pos : 0 < v) (b : ℕ) :
    (finalTable fair A t b (plan (gsLengthSq A) v n).reverse).map (read (rank A v)) =
      RecPlan.build fair n b A t v := by
  rw [plan_final A t pos]
  exact decode_map _

theorem trace_tail (tr : Spine.Trace xs n (pre ++ f :: post)) :
    Spine.Trace xs n (f :: post) := by
  induction pre with
  | nil => exact tr
  | cons a pre ih =>
    rw [List.cons_append] at tr
    cases he : pre ++ f :: post with
    | nil => simp at he
    | cons g gs =>
      rw [he] at tr
      apply ih
      rw [he]
      cases tr with
      | more _ _ rest => exact rest

/-- Every suffix has enough fuel even when restarted with its local rank. -/
theorem trace_length (tr : Spine.Trace xs n fs) :
    ∀ {f : Frame n}, fs.head? = some f → fs.length ≤ f.remaining + 1 := by
  induction tr with
  | @last g _ _ =>
    intro f hd
    obtain rfl : g = f := Option.some.inj hd
    exact Nat.succ_le_succ (Nat.zero_le _)
  | @more a g gs _ edge _ ih =>
    intro f hd
    obtain rfl : a = f := Option.some.inj hd
    exact Nat.succ_le_succ ((ih rfl).trans edge.rank_drop)

/-- Discarding any number of the most recent emissions leaves the
actual joint experiment on the remaining nonempty suffix. -/
theorem joint_drop (A : Spec.Basis p n) (t : Fin p → ℚ) (b : ℕ)
    (pre : List (Frame n)) (f : Frame n) (post : List (Frame n)) :
    (joint fair A t b (pre ++ f :: post).reverse).map (List.drop pre.length) =
      joint fair A t b (f :: post).reverse := by
  induction pre with
  | nil =>
    simp only [List.length_nil, List.nil_append, show List.drop 0 (α := Table) = id from
      funext (fun _ => List.drop_zero), PMF.map_id]
  | cons g pre ih =>
    have eq : List.drop (pre.length+1) (α := Table) = List.drop pre.length ∘ List.tail := by
      funext h
      cases h <;> simp
    rw [List.length_cons, eq, ← PMF.map_comp, List.cons_append]
    refine Eq.trans ?_ ih
    cases he : pre ++ f :: post with
    | nil => simp at he
    | cons a rest => rw [tail_joint]

/-- Full typed joint law restarted at any frame, with the local fuel
bound and the original rank budget. -/
theorem suffix_archive (tr : Spine.Trace (gsLengthSq A) n (pre ++ f :: post))
    (t : Fin p → ℚ) (b : ℕ) :
    let B := Projector.image A f.start
    let y := projectOff A f.start t
    let d := f.cols - (Projector.step B f.variance n).cut.val
    ((joint fair A t b (pre ++ f :: post).reverse).map (List.drop pre.length)).map (unpack d) =
      archive fair n b (f.cols+1) B y f.variance := by
  intro B y d
  have tail := trace_tail tr
  have bound : (f :: post).length ≤ f.cols + 1 := by
    refine (trace_length tail rfl).trans (Nat.succ_le_succ ?_)
    rw [f.remaining_eq]
    exact Nat.sub_le ..
  rw [joint_drop, trace_joint fair tail t b rfl _ bound]
  change ((archive fair n b (f.cols+1) B y f.variance).map store).map (unpack d) = _
  erw [PMF.map_comp, unpack_store, PMF.map_id]

/-- Marginal of each table in the one draw of the full history. -/
theorem suffix_build (tr : Spine.Trace (gsLengthSq A) n (pre ++ f :: post))
    (t : Fin p → ℚ) (b : ℕ) :
    let B := Projector.image A f.start
    let y := projectOff A f.start t
    let d := f.cols - (Projector.step B f.variance n).cut.val
    (joint fair A t b (pre ++ f :: post).reverse).map
      (fun h => read d (top (h.drop pre.length))) =
      RecPlan.build fair n b B y f.variance := by
  intro B y d
  have h := congrArg (PMF.map Prod.fst) (suffix_archive tr t b)
  rw [PMF.map_comp, PMF.map_comp] at h
  exact h.trans (archive_fst fair n b (f.cols+1) B y f.variance)

/-- At every adjacent pair, retain the complete deeper history and
conditionally sample just the one new ordered table. -/
theorem joint_forest (A : Spec.Basis p n) (t : Fin p → ℚ) (b : ℕ)
    (pre : List (Frame n)) (f g : Frame n) (post : List (Frame n)) :
    let μ := joint fair A t b (pre ++ f :: g :: post).reverse
    let B := Projector.image A g.start
    let y := projectOff A g.start t
    let j := depth n g.result.index
    let w := Regime.pad n
    μ.map (List.drop pre.length) =
      (μ.map (List.drop (pre.length+1))).bind fun h =>
        let r := marks B y g.variance n g.result (top h)
        (iidList (ProjectForest.one j w r.sample) (Cover.repetitions g.cols w b)).map
          (fun trees =>
            erase (TableRows.select (TableRows.score B y)
              (TableRows.margin n (Pick.qSq f.variance n f.result.index)) trees.flatten) :: h) := by
  intro μ B y j w
  have tail : μ.map (List.drop (pre.length+1)) = joint fair A t b (g :: post).reverse := by
    have eq := joint_drop A t b (pre ++ [f]) g post
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append] at eq
    exact eq
  rw [tail]
  unfold μ
  rw [joint_drop, joint_bind]
  apply congrArg (PMF.bind _)
  funext h
  rw [kernel, PMF.monad_map_eq_map, recorded_forest]
  erw [PMF.map_comp, PMF.map_comp]
  rfl

/-- Shape for all supported histories. Zero-sized rows and empty tables
are allowed and kept distinct. -/
theorem joint_shape (tr : Spine.Trace (gsLengthSq A) n fs) {h : History}
    (mem : h ∈ (joint fair A t b fs.reverse).support) :
    List.Forall₂ (fun f ys => Width f.remaining ys) fs h ∧ h.getLast? = some terminal := by
  induction tr generalizing h with
  | @last f ctx stop =>
    obtain rfl : h = [terminal] := (PMF.mem_support_pure_iff _ _).mp mem
    have zero : f.remaining = 0 := by rw [Frame.remaining, ctx.terminal.mp stop, Nat.sub_self]
    refine ⟨.cons ?_ .nil, rfl⟩
    rw [zero]
    exact width_erase ([fun _ => 0] : Rows 0)
  | @more f g gs _ edge _ ih =>
    rw [joint_bind] at mem
    obtain ⟨rest, hr, ht⟩ := (PMF.mem_support_bind_iff ..).mp mem
    obtain ⟨ys, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
    obtain ⟨shape, last⟩ := ih hr
    have w := kernel_width hy
    rw [edge.cols] at w
    refine ⟨.cons w shape, ?_⟩
    cases rest with
    | nil => contradiction
    | cons x rest => exact last

#print axioms rank
#print axioms unpack
#print axioms unpack_store
#print axioms decode_map
#print axioms trace_tail
#print axioms trace_length
#print axioms plan_final
#print axioms plan_typed
#print axioms joint_drop
#print axioms suffix_archive
#print axioms suffix_build
#print axioms joint_forest
#print axioms joint_shape

end CVPRelease.SpineLaw
