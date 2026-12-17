import ExactCVP.ReleaseTableRowsLaw

/-!
# Empty outputs really occur

With every tape bit false, every record goes left at the root. Regardless of
what happens at the inner levels, no partner ever arrives on the right.
This gives an explicit support witness for every finite repetition budget.
-/

namespace CVPRelease.TableRows

open CVP CVP.PairStream CVP.BinaryFiber CVP.IntegerAveraging GDD.Prob
open Front (Bits)

variable {p m B N : ℕ}

section OneSide

variable (rules : Rules (Vec m) (Vec m))

private theorem ascend_left (r : Digit N) (hr : r.2 = false) (ds : List (Digit N))
    (z : Vec m) (s : Middle N (Vec m) (Vec m)) (a : RootEvent N (Vec m) (Vec m))
    (ha : (Front.ascend rules r ds z s).2 = some a) : ∃ y, a.2 = Sum.inl y := by
  induction ds generalizing z s with
  | nil =>
    simp only [Front.ascend, Option.some.injEq] at ha
    subst a
    exact ⟨z, by simp [onSide, hr]⟩
  | cons d ds ih =>
    rw [Front.ascend] at ha
    split at ha
    · contradiction
    · exact ih _ _ ha

private theorem advance_left (C : ℕ) (s : Tree N (Vec m) (Vec m)) (x : Record N (Vec m))
    (hs : ∀ k, (s.buckets k).right = []) (hx : x.rootDigit.2 = false) :
    (Front.advance rules (List.take C) s x).2 = [] ∧
      ∀ k, ((Front.advance rules (List.take C) s x).1.buckets k).right = [] := by
  cases ha : (Front.ascend rules x.rootDigit x.inner x.value s.slots).2 with
  | none =>
    simp only [Front.advance, ha]
    exact ⟨trivial, hs⟩
  | some a =>
    obtain ⟨z, hz⟩ := ascend_left rules _ hx _ _ _ a ha
    rcases a with ⟨k, side⟩
    change side = Sum.inl z at hz
    subst side
    simp only [Front.advance, ha, Front.store, PairStream.root, PairStream.insert, hs,
      List.take_nil, List.map_nil, true_and]
    intro i
    cases Front.sameRoot i k <;> simp [hs]

/-- A one-sided batch emits no root, even with arbitrary marks and inner digits. -/
theorem loop_left (T C : ℕ) (s : Tree N (Vec m) (Vec m)) (xs : Cover.Batch N m)
    (hs : ∀ k, (s.buckets k).right = []) (hx : ∀ x ∈ xs, x.rootDigit.2 = false) :
    Front.loop rules T C s xs = [] := by
  induction T generalizing C s xs with
  | zero => rfl
  | succ T ih =>
    cases C with
    | zero => rfl
    | succ C =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        obtain ⟨noEdge, inv⟩ := advance_left rules (C+1) s x hs (hx x List.mem_cons_self)
        rw [Front.loop]
        simp only [noEdge, List.map_nil, List.nil_append]
        exact ih _ _ _ inv (fun y hy => hx y (List.mem_cons_of_mem _ hy))

end OneSide

private theorem readList_false {a : ℕ} {α : Type} (f : Bits a → α) (n : ℕ) :
    Front.readList f n (fun _ => false) = List.replicate n (f (fun _ => false)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Front.readList, List.replicate_succ]
    exact congrArg (List.cons (f (fun _ => false))) ih

private theorem record_false (p j : ℕ) (sample : Bits B → Vec m) :
    (Front.readRecord p sample j (fun _ => false)).rootDigit.2 = false := by
  cases j <;> rfl

theorem execute_false (split : Front.Split 0 m m) (order : Front.Order 0 m m)
    (j w R : ℕ) (sample : Bits B → Vec m) :
    Front.execute split order j m w R (fun _ => sample) (fun _ => false) = [] := by
  rw [Front.execute, Front.runForest, Front.readHistory]
  erw [readList_false, List.flatMap_eq_nil_iff]
  intro r hr
  rw [List.eq_of_mem_replicate hr, Front.runTree]
  apply loop_left _ _ _ _ _ (fun _ => rfl)
  change ∀ x ∈ Front.readList (Front.readRecord (Front.groupBits j) sample j)
    (Front.arrivals m 0 w) (fun _ => false), x.rootDigit.2 = false
  rw [readList_false]
  intro x hx
  rw [List.eq_of_mem_replicate hx]
  exact record_false ..

/-- A concrete empty output on every input geometry and for every sampler. -/
theorem rows_false (A : Matrix (Fin p) (Fin m) ℚ) (t : Fin p → ℚ) (qSq : ℚ) (n₀ : ℕ)
    (order : Order m) (j w R : ℕ) (sample : Bits B → Vec m) :
    rows A t qSq n₀ order j w R sample (fun _ => false) = [] := by
  rw [rows, raw, execute_false, select_nil]

section Support

variable {E : Type*} [NormedAddCommGroup E] {K : AddSubgroup E}
    (e : K ≃+ ((Fin (15 * 0) ⊕ Fin m) → ℤ)) (M : Maps (15 * 0) m)
    (b : K ≃+ Vec m) (order : Order m) (t : E) (q : ℝ) (n₀ j w : ℕ)
    (sample : Bits B → Vec m)

/-- The empty table has positive mass even at a positive repetition count.
This does not rely on any approximation property of the marks. -/
theorem empty_mem_support (R : ℕ) :
    ∅ ∈ (Cover.tableLaw e M b order t q n₀ (Front.groups j) j w sample R).support := by
  let x : Tape m j w B R := fun _ => false
  have noRoots : Cover.collect (Cover.output e M b order w) (batches j w R sample x) = [] :=
    (execute_eq e M b order j w R sample x).symm.trans (execute_false ..)
  rw [Cover.tableLaw, PMF.mem_support_map_iff]
  refine ⟨_, batches_support j w R sample x, Cover.table_empty_of_no_output _ _ _ _ _ _ _ _ _ ?_⟩
  have h := congrArg (List.map b.symm) noRoots
  rw [Cover.collect, List.map_flatMap, List.map_nil] at h
  exact h

theorem tableLaw_zero (N : ℕ) [NeZero N] :
    Cover.tableLaw e M b order t q n₀ N j w sample 0 = PMF.pure ∅ := by
  rw [Cover.tableLaw, iidList_zero, PMF.pure_map, Cover.table_nil]

end Support

#print axioms ascend_left
#print axioms advance_left
#print axioms loop_left
#print axioms readList_false
#print axioms record_false
#print axioms execute_false
#print axioms rows_false
#print axioms empty_mem_support
#print axioms tableLaw_zero

end CVPRelease.TableRows
