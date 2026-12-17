import ExactCVP.ReleaseChronologyMiddle
import ExactCVP.ReleaseChronologyRoot

/-!
# Order of the visited occurrences

The trigger is the later endpoint. In a single burst the earlier endpoint
increases strictly. The proof follows both scans from any compatible
history. It uses no ordering of keys or addresses.
-/

namespace CVPRelease.Chronology

variable {u : ℕ} {κ : Type*}

/-- A genuine oriented pair from this key, triggered at the later position. -/
structure Legal (key : Fin u → κ) (side : Fin u → Bool) (p : Hit u) : Prop where
  left_key : key p.2.1 = key p.1
  right_key : key p.2.2 = key p.1
  left_side : side p.2.1 = false
  right_side : side p.2.2 = true
  trigger : p.1.val = max p.2.1.val p.2.2.val

/-- Lexicographic order by triggering event and then by earlier partner. -/
def Before (p q : Hit u) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ min p.2.1.val p.2.2.val < min q.2.1.val q.2.2.val)

structure Trace (key : Fin u → κ) (side : Fin u → Bool)
    (is : List (Fin u)) (ps : List (Hit u)) : Prop where
  valid : ∀ p ∈ ps, p.1 ∈ is ∧ Legal key side p
  ordered : ps.Pairwise Before

variable {key : Fin u → κ} {side : Fin u → Bool} {a : Layout u}
    {i : Fin u} {is : List (Fin u)} {ps qs : List (Hit u)}

theorem Trace.nil : Trace key side is [] :=
  ⟨by simp, .nil⟩

theorem Trace.within {n : ℕ} (h : Trace key side ((List.finRange u).take n) ps)
    (p : Hit u) (hp : p ∈ ps) : p.1.val < n := by
  have ht := (List.mem_take_iff_idxOf_lt (List.mem_finRange p.1)).mp (h.valid p hp).1
  simpa only [List.idxOf_finRange] using ht

theorem Trace.sublist (h : Trace key side is ps) (hs : qs.Sublist ps) :
    Trace key side is qs :=
  ⟨fun p hp => h.valid p (hs.subset hp), h.ordered.sublist hs⟩

theorem Trace.prepend (hp : Trace key side [i] ps) (hq : Trace key side is qs)
    (hi : ∀ j ∈ is, i < j) : Trace key side (i :: is) (ps ++ qs) := by
  have e (p) (h : p ∈ ps) : p.1 = i := List.mem_singleton.mp (hp.valid p h).1
  constructor
  · refine List.forall_mem_append.mpr ⟨?_, ?_⟩
    · exact fun p h => ⟨List.mem_cons.mpr (.inl (e p h)), (hp.valid p h).2⟩
    · exact fun q h => ⟨List.mem_cons.mpr (.inr (hq.valid q h).1), (hq.valid q h).2⟩
  · refine List.pairwise_append.mpr ⟨hp.ordered, hq.ordered, ?_⟩
    intro p h q g
    exact .inl ((e p h).trans_lt (hi _ (hq.valid q g).1))

/-- Distinct appearances of an equal payload are still distinct endpoints.
No oriented pair of input positions is read twice. -/
theorem Trace.nodup_pairs (h : Trace key side is ps) : (ps.map Prod.snd).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  apply h.ordered.imp_of_mem
  intro p q hp hq e eq
  have ep := (h.valid p hp).2.trigger
  have eq' := (h.valid q hq).2.trigger
  rcases e with lt | ⟨_, lt⟩
  · change p.1.val < q.1.val at lt
    rw [ep, eq, ← eq'] at lt
    exact lt_irrefl _ lt
  · rw [eq] at lt
    exact lt_irrefl _ lt

/-- Contents are ordered and earlier than every remaining arrival. -/
structure Earlier (key : Fin u → κ) (side : Fin u → Bool) (is : List (Fin u))
    (k : κ) (b : Bool) (row : List (Fin u)) : Prop where
  sorted : row.Pairwise (· < ·)
  valid : ∀ j ∈ row, key j = k ∧ side j = b ∧ ∀ t ∈ is, j < t

variable {k : κ} {b : Bool} {row : List (Fin u)}

theorem Earlier.tail (h : Earlier key side (i :: is) k b row) :
    Earlier key side is k b row := by
  refine ⟨h.sorted, ?_⟩
  intro j hj
  obtain ⟨hk, hb, ht⟩ := h.valid j hj
  exact ⟨hk, hb, (List.forall_mem_cons.mp ht).2⟩

theorem Earlier.push (h : Earlier key side (i :: is) (key i) b row)
    (e : side i = b) (hi : ∀ t ∈ is, i < t) :
    Earlier key side is (key i) b (row ++ [i]) := by
  constructor
  · refine List.pairwise_append.mpr ⟨h.sorted, List.pairwise_singleton _ _, ?_⟩
    intro j hj t ht
    rw [List.mem_singleton.mp ht]
    exact (h.valid j hj).2.2 i List.mem_cons_self
  · refine List.forall_mem_append.mpr ⟨h.tail.valid, ?_⟩
    intro j hj
    rw [List.mem_singleton.mp hj]
    exact ⟨rfl, e, hi⟩

/-- Order in the slice of one row is exactly the tie order for its trigger. -/
theorem Earlier.burst (h : Earlier key side (i :: is) (key i) b row)
    (B : ℕ) (f : Fin u → Hit u)
    (hf : ∀ j ∈ row, (f j).1 = i ∧ min (f j).2.1.val (f j).2.2.val = j.val ∧
      Legal key side (f j)) :
    Trace key side [i] ((row.take B).map f) := by
  constructor
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have e := hf j (List.mem_of_mem_take hj)
    exact ⟨List.mem_singleton.mpr e.1, e.2.2⟩
  · rw [List.pairwise_map]
    refine (h.sorted.take (i := B)).imp_of_mem ?_
    intro j l hj hl lt
    obtain ⟨ej, mj, _⟩ := hf j (List.mem_of_mem_take hj)
    obtain ⟨el, ml, _⟩ := hf l (List.mem_of_mem_take hl)
    exact .inr ⟨ej.trans el.symm, by rw [mj, ml]; exact lt⟩

/-- Slot contents at every named address, before consuming `is`. -/
def History (a : Layout u) (key : Fin u → κ) (side : Fin u → Bool)
    (s : Fin u → Rows u) (is : List (Fin u)) : Prop :=
  ∀ j, Earlier key side is (key j) false (s (a.addr j)).left.toList ∧
    Earlier key side is (key j) true (s (a.addr j)).right.toList

variable {s : Fin u → Rows u}

theorem History.blank : History a key side (fun _ => .blank) is :=
  fun _ => ⟨⟨.nil, by simp [Rows.blank]⟩, ⟨.nil, by simp [Rows.blank]⟩⟩

theorem History.next (h : History a key side s (i :: is)) (ha : a.Exact key)
    (hi : ∀ j ∈ is, i < j) (B : ℕ) :
    History a key side (rootStep a side s i B).1 is := by
  intro j
  by_cases e : key j = key i
  · simp only [rootStep, (ha.addr_eq j i).mpr e, e, Function.update_self]
    obtain ⟨hl, hr⟩ := h i
    cases hside : side i <;> simp only [Rows.arrive, Array.toList_push]
    · exact ⟨hl.push hside hi, hr.tail⟩
    · exact ⟨hl.tail, hr.push hside hi⟩
  · simp only [rootStep, Function.update_of_ne (mt (ha.addr_eq j i).mp e)]
    exact ⟨(h j).1.tail, (h j).2.tail⟩

theorem History.burst (h : History a key side s (i :: is)) (B : ℕ) :
    Trace key side [i] (rootStep a side s i B).2.out := by
  obtain ⟨hl, hr⟩ := h i
  unfold rootStep
  cases e : side i <;> simp only [Rows.arrive, visit_spec, List.drop_zero]
  · apply hr.burst
    intro j hj
    obtain ⟨hk, hb, ht⟩ := hr.valid j hj
    have le : j.val ≤ i.val := (ht i List.mem_cons_self).le
    exact ⟨rfl, min_eq_right le, rfl, hk, e, hb, (max_eq_left le).symm⟩
  · apply hl.burst
    intro j hj
    obtain ⟨hk, hb, ht⟩ := hl.valid j hj
    have le : j.val ≤ i.val := (ht i List.mem_cons_self).le
    exact ⟨rfl, min_eq_left le, hk, rfl, hb, e, (max_eq_right le).symm⟩

theorem rootScan_trace (ha : a.Exact key) (h : History a key side s is)
    (hs : is.Pairwise (· < ·)) (B : ℕ) :
    let r := rootScan a side B s is
    Trace key side (is.take r.events) r.out := by
  induction is generalizing B s with
  | nil => cases B <;> exact .nil
  | cons i is ih =>
    cases B with
    | zero => exact .nil
    | succ b =>
      obtain ⟨hi, ht⟩ := List.pairwise_cons.mp hs
      simp only [rootScan, Report.step, Nat.one_add, List.take_succ_cons]
      exact (h.burst (b + 1)).prepend (ih (h.next ha hi (b + 1)) ht _)
        (fun j hj => hi j (List.mem_of_mem_take hj))

theorem rootPass_trace (ha : a.Exact key) (side : Fin u → Bool) (B : ℕ) :
    let r := rootPass a side B
    Trace key side ((List.finRange u).take r.events) r.out :=
  rootScan_trace ha .blank (List.pairwise_lt_finRange u) B


/-- The full rows below are a proof witness for the middle scan. The
executable middle table never allocates these histories. -/
def Rows.first (r : Rows u) : First u := ⟨r.left.toList.head?, r.right.toList.head?⟩

/-- Projecting after insertion gives precisely the two stored first IDs.
Any emitted pair is the first partner of that burst. -/
theorem Rows.first_arrive (r : Rows u) (right : Bool) (i : Fin u) :
    let p := r.first.arrive right i
    let q := r.arrive right i 1
    p.1 = q.1.first ∧ p.2.Sublist q.2.out := by
  cases hl : r.left.toList <;> cases hr : r.right.toList <;> cases right <;>
    simp [first, First.arrive, Rows.arrive, hl, hr, visit_spec, Option.toList]

theorem midStep_first (a : Layout u) (side : Fin u → Bool) (s : Fin u → Rows u) (i : Fin u) :
    let p := midStep a side (fun j => (s j).first) i
    let q := rootStep a side s i 1
    p.1 = (fun j => (q.1 j).first) ∧ p.2.Sublist q.2.out := by
  have h := (s (a.addr i)).first_arrive (side i) i
  refine ⟨?_, h.2⟩
  funext j
  by_cases e : j = a.addr i
  · subst j
    simp only [midStep, rootStep, Function.update_self]
    exact h.1
  · simp only [midStep, rootStep, Function.update_of_ne e]

theorem midScan_trace (ha : a.Exact key) (h : History a key side s is)
    (hs : is.Pairwise (· < ·)) :
    let ps := (midScan a side (fun j => (s j).first) is).out
    Trace key side is ps ∧ ps.Pairwise (fun p q => p.1 < q.1) := by
  induction is generalizing s with
  | nil => exact ⟨.nil, .nil⟩
  | cons i is ih =>
    obtain ⟨hi, ht⟩ := List.pairwise_cons.mp hs
    obtain ⟨he, hb⟩ := midStep_first a side s i
    have hp := (h.burst 1).sublist hb
    obtain ⟨hq, hs'⟩ := ih (h.next ha hi 1) ht
    simp only [midScan, Report.step, he]
    refine ⟨hp.prepend hq hi, List.pairwise_append.mpr ⟨?_, hs', ?_⟩⟩
    · have short (xs : List (Hit u)) (hx : xs.length ≤ 1) :
          xs.Pairwise (fun p q => p.1 < q.1) := by
        match xs with
        | [] => exact .nil
        | [_] => exact List.pairwise_singleton _ _
        | _ :: _ :: _ => simp at hx
      exact short _ (First.burst _ _ _).1
    · intro p hp' q hq'
      rw [List.mem_singleton.mp (hp.valid p hp').1]
      exact hi q.1 (hq.valid q hq').1

theorem middlePass_trace (ha : a.Exact key) (side : Fin u → Bool) :
    let ps := (middlePass a side).out
    Trace key side (List.finRange u) ps ∧ ps.Pairwise (fun p q => p.1 < q.1) :=
  midScan_trace ha .blank (List.pairwise_lt_finRange u)

end CVPRelease.Chronology
