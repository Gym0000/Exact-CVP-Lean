import CVP.PairStream
import CVP.CircleTree
import Mathlib
import ExactCVP.ReleaseChronologyIndex
import ExactCVP.ReleaseChronologyOrder
import ExactCVP.ReleaseChronologyTree
import ExactCVP.ReleaseChronologyReindex

/-!
# Chronological finite regrouping for PairStream

* `indexed_exact` takes arbitrary natural-valued addresses on one event list.
  Both comparisons are list equalities, first at occurrence IDs and then at payloads.
* `indexed_visits` bounds the two ordered traces. In particular, root triggers
  lie in the consumed prefix and every partner visit yields a distinct ID pair.
* `fromGroups_correct` turns grouped event IDs into reusable indexers.
* `regroup_reindex` preserves both answers and work when the numbering changes.
* `regroup_exact` needs correct assignments only along the actual execution.
* `fixed_height` packages the simulation and visit bounds for reusable indexers.
  Its height counts the root. Index construction is external to the transition count.

For a local build, check the files with suffixes `Base`, `Index`, `Middle`,
`Root`, `Order`, `Tree`, `Reindex`, then this entry point. The optional
`Tests` and `Axioms` modules follow in that order.
-/

namespace CVPRelease.Chronology

open CVP.PairStream

variable {α κ : Type*} {m : ℕ}

/-- A common address vector can be used in either pass. In the ID comparisons
each tag is the key of the triggering occurrence, and each pair retains its
left and right input positions. No equality test on payloads is needed. -/
theorem indexed_exact [DecidableEq κ] (xs : Events κ α) (home : Fin xs.length → ℕ)
    (bounded : ∀ i, home i < xs.length)
    (same : ∀ i j, home i = home j ↔ keys xs i = keys xs j) (B : ℕ) :
    let a : Layout xs.length := ⟨home, bounded⟩
    let p := middlePass a (sides xs)
    let q := rootPass a (sides xs) B
    p.out.map (decode (keys xs) id) =
      (run (keyed middleStep) (fun _ => .vacant) (numbered xs)).2 ∧
    p.out.map (decode (keys xs) (values xs)) =
      (run (keyed middleStep) (fun _ => .vacant) xs).2 ∧
    q.out.map (decode (keys xs) id) =
      (run (keyed (root id)) (fun _ => empty) (numbered xs)).2.take B ∧
    q.out.map (decode (keys xs) (values xs)) =
      (run (keyed (root id)) (fun _ => empty) xs).2.take B := by
  intro a p q
  exact ⟨middle_ids xs a same, middle_decoded xs a same,
    root_ids xs a same B, root_decoded xs a same B⟩

/-- Visit bounds on the actual ordered traces. The middle triggers are
strictly increasing. Root ties are broken by the earlier endpoint, and
even the trigger of the last partial burst must lie in the consumed prefix. -/
theorem indexed_visits {u : ℕ} (key : Fin u → κ) (side : Fin u → Bool)
    (a : Layout u) (ha : a.Exact key) (B : ℕ) :
    let p := middlePass a side
    let q := rootPass a side B
    p.events = u ∧ p.partners = 0 ∧ p.out.length ≤ u ∧
    Trace key side (List.finRange u) p.out ∧ p.out.Pairwise (fun x y => x.1 < y.1) ∧
    q.events ≤ u ∧ q.partners = q.out.length ∧ q.partners ≤ B ∧
    (q.events = u ∨ q.partners = B) ∧
    Trace key side ((List.finRange u).take q.events) q.out ∧
    (q.out.map Prod.snd).Nodup := by
  obtain ⟨me, mp, ml⟩ := middlePass_visits a side
  obtain ⟨mt, ms⟩ := middlePass_trace ha side
  obtain ⟨re, rp, rb, done⟩ := rootPass_visits a side B
  have rt := rootPass_trace ha side B
  exact ⟨me, mp, ml, mt, ms, re, rp, rb, done, rt, rt.nodup_pairs⟩

/-- A height of one is a direct root pass. For any positive height the
per-level counts are nonincreasing and bounded by the inspected prefix
length. Each root partner visit produces exactly one retained answer. -/
theorem fixed_height [DecidableEq κ] (R : Rules α κ) (P : Plan m κ) (good : P.Good)
    (J T B : ℕ) (positive : 0 < J) (xs : List (Record m α))
    (depth : ∀ p ∈ xs, p.inner.length + 1 = J) :
    let r := regroup R P (J - 1) T B xs
    r.out = capped R T B xs ∧ Budget r (J - 1) (min T xs.length) B ∧
      r.visits ≤ J * min T xs.length + B := by
  have hd (p) (hp : p ∈ xs.take T) : p.inner.length = J - 1 := by
    rw [← depth p (List.mem_of_mem_take hp), Nat.add_sub_cancel]
  have hb := regroup_visits R P (J - 1) T B xs
  have ht := hb.total
  rw [Nat.sub_add_cancel positive] at ht
  exact ⟨regroup_exact R P _ _ _ xs (good.indexed R P _ _) hd, hb, ht⟩

end CVPRelease.Chronology
