module

public import CVP.FirstBuckets

/-!
# Two resolutions at the root of the averaging tree

A group and a coarse key select a bin. Each side stores its own fine-key
membership table and a list in reverse arrival order. Inserting a fresh
record emits one pair per earlier opposite record. Repeated fine keys cost
one membership test and never cause a second scan of the opposite side.
-/

@[expose] public section
namespace CVP.FineRoot
open PairStream PairMoments

variable {α ι : Type*}

structure Side (α ι : Type*) where
  used : ι → Bool
  stack : List α

structure Bin (α ι : Type*) where
  left : Side α ι
  right : Side α ι

def blank : Side α ι := ⟨fun _ => false, []⟩
def emptyBin : Bin α ι := ⟨blank,blank⟩

variable [DecidableEq ι] (fine : α → ι)

def add (s : Side α ι) (x : α) : Side α ι :=
  if s.used (fine x) then s else ⟨Function.update s.used (fine x) true, x :: s.stack⟩

/-- The limiter is applied before the list of response pairs is built. -/
def offer (limit : List α → List α) (s : Bin α ι) :
    α ⊕ α → Bin α ι × List (α × α)
  | .inl x =>
    (⟨add fine s.left x,s.right⟩,
      if s.left.used (fine x) then [] else (limit s.right.stack).map (x, ·))
  | .inr y =>
    (⟨s.left,add fine s.right y⟩,
      if s.right.used (fine y) then [] else (limit s.left.stack).map (·, y))

theorem offer_take (q : ℕ) (s : Bin α ι) (z : α ⊕ α) :
    offer fine (List.take q) s z = ((offer fine id s z).1,(offer fine id s z).2.take q) := by
  cases z <;> simp only [offer,id] <;> split <;> simp [List.map_take]

/-- Reference list in chronological order, starting from an arbitrary
partly filled bin. The implementation never traverses this list. -/
def afterSide (s : Side α ι) (xs : List α) :=
  s.stack.reverse ++ (firsts fine xs).filter fun x => !(s.used (fine x))

theorem after_cons (s : Side α ι) (x : α) (xs : List α) :
    afterSide fine s (x::xs) = afterSide fine (add fine s x) xs := by
  cases hx : s.used (fine x) with
  | true =>
    have e : (fun a => !s.used (fine a) && !decide (fine a = fine x)) =
        (fun a => !s.used (fine a)) := by
      funext a
      by_cases h : fine a = fine x <;> simp [h,hx]
    simp [afterSide,add,hx,firsts,List.filter_filter,e]
  | false =>
    have e : (fun a => !s.used (fine a) && !decide (fine a = fine x)) =
        (fun a => !Function.update s.used (fine x) true (fine a)) := by
      funext a
      by_cases h : fine a = fine x
      · simp [h]
      · simp [h]
    simp [afterSide,add,hx,firsts,List.filter_filter,e]

def view (s : Bin α ι) : Bucket α := ⟨s.left.stack.reverse,s.right.stack.reverse⟩

def after (s : Bin α ι) (xs : List (α ⊕ α)) : Bucket α :=
  ⟨afterSide fine s.left (split xs).left,afterSide fine s.right (split xs).right⟩

theorem after_offer (s : Bin α ι) (x : α ⊕ α) (xs : List (α ⊕ α)) :
    after fine s (x::xs) = after fine (offer fine id s x).1 xs := by
  cases x <;> simp [after,split,offer,after_cons, List.filterMap_cons, Sum.getLeft?,Sum.getRight?]

private theorem cross_insert (s : Bucket α) (x : α ⊕ α) :
    (cross s ++ (root id s x).2).Perm (cross (insert s x)) := by
  simpa only [run,List.append_nil,List.foldl_cons,List.foldl_nil,root] using
    (root_invariant s [x]).2

theorem offer_bag (s : Bin α ι) (x : α ⊕ α) :
    (cross (view s) ++ (offer fine id s x).2).Perm (cross (view (offer fine id s x).1)) := by
  cases x with
  | inl a =>
    cases h : s.left.used (fine a) with
    | true => simp [offer,add,h]
    | false =>
      have he : view (offer fine id s (.inl a)).1 = PairStream.insert (view s) (.inl a) := by
        simp [offer,add,h,view,PairStream.insert]
      rw [he]
      refine List.Perm.trans ?_ (cross_insert (view s) (.inl a))
      simp only [offer,h,Bool.false_eq_true,↓reduceIte,root,view,id]
      exact List.Perm.append_left _ ((List.reverse_perm _).symm.map _)
  | inr a =>
    cases h : s.right.used (fine a) with
    | true => simp [offer,add,h]
    | false =>
      have he : view (offer fine id s (.inr a)).1 = PairStream.insert (view s) (.inr a) := by
        simp [offer,add,h,view,PairStream.insert]
      rw [he]
      refine List.Perm.trans ?_ (cross_insert (view s) (.inr a))
      simp only [offer,h,Bool.false_eq_true,↓reduceIte,root,view,id]
      exact List.Perm.append_left _ ((List.reverse_perm _).symm.map _)

theorem run_spec (s : Bin α ι) (xs : List (α ⊕ α)) :
    view (run (offer fine id) s xs).1 = after fine s xs ∧
    (cross (view s) ++ (run (offer fine id) s xs).2).Perm (cross (after fine s xs)) := by
  induction xs generalizing s with
  | nil => simp [run,after,afterSide,firsts,split,view]
  | cons x xs ih =>
    rw [after_offer,run]
    have h := ih (offer fine id s x).1
    refine ⟨h.1,?_⟩
    rw [← List.append_assoc]
    exact ((offer_bag fine s x).append_right _).trans h.2

theorem kept_pairs (xs : List (α ⊕ α)) :
    (run (offer fine id) emptyBin xs).2.Perm
      ((firsts fine (split xs).left).product (firsts fine (split xs).right)) := by
  simpa [emptyBin,view,blank,cross,after,afterSide,List.product] using (run_spec fine emptyBin xs).2

end CVP.FineRoot
