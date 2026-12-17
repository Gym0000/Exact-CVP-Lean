import ExactCVP.ReleaseSpineLaw
import ExactCVP.ReleaseForestRun
import ExactCVP.ReleaseForestCost
import ExactCVP.ReleaseInputBounds
import ExactCVP.ReleaseFilterWidths
import ExactCVP.ReleaseJoinEnvelope
import ExactCVP.ReleaseRecursiveWidth

/-!
# The filter saving on the actual backward reader

The first frame supplies the filter bit. An emission uses the *second*
frame of a chronological pair. Its incoming dimension is exactly the
outgoing dimension of the first. All subsequent drops are strict.
-/

namespace CVPRelease.SpineBudget

open CVPBase (gsLengthSq)
open Spine (Frame Follows Trace)
open SpineLaw (rank edges confidence Agreement)
open ForestCost (total rows)

variable {p n d b r : ℕ} {A : Spec.Basis p n} {t : Fin p → ℚ} {q : ℚ}
    {xs : Fin n → ℚ} {fs back : List (Frame n)} {f g : Frame n}

/-- Remaining rank allowed by the actual cut filter. -/
def residual (n d : ℕ) := n - 16*d

/-- Maximum size of a single projected forest, including all repetitions. -/
def rowLimit (n d : ℕ) := rows n (confidence n) (residual n d)

theorem filter_cut (ok : GridSolve.allowed A d q = true) :
    16*d ≤ (Projector.step A q n).cut.val ∧ 16*d ≤ n ∧ rank A q ≤ residual n d := by
  have h : 16*d ≤ (Projector.step A q n).cut.val := of_decide_eq_true ok
  exact ⟨h, h.trans (Nat.le_of_lt_succ (Projector.step A q n).cut.isLt),
    Nat.sub_le_sub_left h n⟩

theorem first_remaining (A : Spec.Basis p n) (q : ℚ) :
    (Spine.call (gsLengthSq A) 0 q n).remaining = rank A q := by
  rw [Frame.remaining_eq, Frame.cut, SpineLaw.initial_step]
  rfl

theorem initial (law : Agreement A t q b back) :
    back.reverse.head? = some (Spine.call (gsLengthSq A) 0 q n) := by
  rw [law.records, List.reverse_reverse, Spine.head_plan]

theorem outgoing (law : Agreement A t q b back) (hf : f ∈ back.reverse) :
    f.remaining ≤ rank A q := by
  obtain ⟨rest, hr⟩ := List.head?_eq_some_iff.mp (initial law)
  have descend := law.trace.descent
  rw [hr] at hf descend
  rcases List.mem_cons.mp hf with rfl | h
  · exact (first_remaining A q).le
  · exact ((List.pairwise_cons.mp descend).1 _ h).le.trans_eq (first_remaining A q)

theorem edge_step (f g : Frame n) (fs : List (Frame n)) :
    edges (f :: g :: fs).reverse = edges (g :: fs).reverse ++ [(f,g)] := by
  simp only [List.reverse_cons, List.append_assoc, List.singleton_append, SpineLaw.edges_snoc]

/-- Membership in the actual order of invocation, with both endpoints. -/
theorem edge_split (e : (f,g) ∈ edges back) :
    ∃ pre post, back.reverse = pre ++ f :: g :: post := by
  induction back with
  | nil => simp [edges] at e
  | cons a rest ih =>
    cases rest with
    | nil => simp [edges, SpineLaw.pairWith] at e
    | cons z rest =>
      rw [SpineLaw.edges_cons, List.mem_cons] at e
      rcases e with eq | mem
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        exact ⟨rest.reverse, [], by simp⟩
      · obtain ⟨pre, post, h⟩ := ih mem
        exact ⟨pre, post ++ [a], by rw [List.reverse_cons, h]; simp⟩

/-- The original filter suffices even when the first frame discards
nothing. In that case the first emission can have rank exactly n. -/
theorem edge_rank (law : Agreement A t q b back) (ok : GridSolve.allowed A d q = true)
    (e : (f,g) ∈ edges back) :
    Follows f g ∧ f ∈ back.reverse ∧ g ∈ back.reverse ∧
    0 < g.cols ∧ g.remaining < g.cols ∧ g.cols ≤ rank A q ∧ g.cols ≤ residual n d ∧
    16*d ≤ g.start := by
  obtain ⟨pre, post, eq⟩ := edge_split e
  have tr := law.trace
  rw [eq] at tr
  have link : Follows f g := (SpineLaw.trace_tail tr).chain.getElem 0 (by simp)
  have hf : f ∈ back.reverse := by rw [eq]; simp
  have h := link.cols.trans_le (outgoing law hf)
  have hd := filter_cut ok
  have saved := h.trans hd.2.2
  refine ⟨link, hf, by rw [eq]; simp, link.removes.trans_le g.cut_le,
    link.rank_drop.trans_eq link.cols.symm, h, saved, ?_⟩
  have := hd.2.1
  unfold Frame.cols residual at saved
  omega

theorem count (law : Agreement A t q b back) :
    (edges back).length + 1 = back.length ∧ (edges back).length ≤ rank A q := by
  have h := SpineLaw.trace_length law.trace (initial law)
  rw [List.length_reverse, first_remaining] at h
  have pos := (Spine.length_plan (gsLengthSq A) q n).1
  rw [SpineLaw.edges_length, law.records, List.length_reverse] at *
  omega

theorem total_append {α : Type*} (u : α → ℕ) (ys zs : List α) :
    total u (ys ++ zs) = total u ys + total u zs := by
  simp only [ForestCost.total_eq, List.map_append, List.sum_append]

/-- Tight geometric sum for a nonempty chronological suffix, counted
in the reverse order. There is no charge for a nonexistent last edge. -/
theorem geometric (tr : Trace xs n fs) (b : ℕ) :
    ∀ {a : Frame n}, fs.head? = some a →
      total (fun e => rows n b e.2.cols) (edges fs.reverse) + 2 * rows n b 0 ≤
        2 * rows n b a.remaining := by
  induction tr with
  | @last f _ _ =>
    intro a ha
    obtain rfl : f = a := Option.some.inj ha
    change 0 + _ ≤ _
    rw [zero_add]
    exact Nat.mul_le_mul_left _ (ForestCost.rows_mono _ _ (Nat.zero_le _))
  | @more f g rest _ link _ ih =>
    intro a ha
    obtain rfl : f = a := Option.some.inj ha
    have h := ih rfl
    have double := ForestCost.rows_double n b link.rank_drop
    rw [edge_step, total_append, ForestCost.total_cons, ForestCost.total, link.cols]
    omega

theorem records_le (law : Agreement A t q b back) (ok : GridSolve.allowed A d q = true) :
    total (fun e => rows n b e.2.cols) (edges back) ≤ ForestCost.recordBudget n b (residual n d) := by
  have h := geometric law.trace b (initial law)
  rw [List.reverse_reverse, first_remaining] at h
  apply le_trans _ (ForestCost.recordBudget_mono n b (filter_cut ok).2.2)
  unfold ForestCost.recordBudget
  omega

end CVPRelease.SpineBudget
