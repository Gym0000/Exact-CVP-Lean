import ExactCVP.ReleaseMiddleCases

/-!
# Reading back the result

The output can be consumed as triples or as a flat word buffer. A pair
is present at an address exactly when its IDs are the first occurrences
on the two sides there.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Middle

open Chronology
open Slots (Exact)

variable {w : Window} {u n k j : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {s : Bank u} {hs : List (Hit u)}
    {i x y : Fin u} {b : Bool}

/-- The raw trigger, left and right identifiers, in that order. -/
def words (hs : List (Hit u)) : List ℤ :=
  hs.flatMap fun h => [(h.1.val : ℤ), (h.2.1.val : ℤ), (h.2.2.val : ℤ)]

theorem words_length (hs : List (Hit u)) : (words hs).length = 3*hs.length := by
  induction hs with
  | nil => rfl
  | cons t hs ih =>
    unfold words at *
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

theorem Hits.wordsAt (h : Hits p hs m) : WordsAt m p.out (words hs) := by
  induction hs generalizing p with
  | nil => exact wordsAt_nil _ _
  | cons t hs ih =>
    have head : Triple m p.out t := h 0 (by simp)
    have tail : Hits {p with out := p.out+3} hs m := by
      intro l hl
      have here := h (l+1) (by simpa)
      rw [List.getElem_cons_succ, show p.out+3*(l+1) = p.out+3+3*l by omega] at here
      exact here
    change WordsAt m p.out ((t.1.val : ℤ) :: (t.2.1.val : ℤ) :: (t.2.2.val : ℤ) :: words hs)
    rw [wordsAt_cons, wordsAt_cons, wordsAt_cons]
    exact ⟨head.1, head.2.1, head.2.2, ih tail⟩

theorem Result.wordsAt (r : Result p a side m) :
    WordsAt m p.out (words (middlePass a side).out) := r.hits.wordsAt

def Complete (c : First u) (l r : Fin u) : Prop := c.left = some l ∧ c.right = some r

theorem complete_arrive (c : First u) (b : Bool) (i l r : Fin u) :
    Complete (c.arrive b i).1 l r ↔ Complete c l r ∨
      ∃ t ∈ (c.arrive b i).2, t.1 = i ∧ t.2 = (l,r) := by
  obtain ⟨a,d⟩ := c
  cases b <;> cases a <;> cases d <;> simp [Complete, First.arrive, Option.toList]

theorem complete_step (a : Layout u) (side : Fin u → Bool) (s : Bank u) (i x l r : Fin u) :
    Complete ((midStep a side s i).1 x) l r ↔ Complete (s x) l r ∨
      ∃ t ∈ (midStep a side s i).2, a.addr t.1 = x ∧ t.2 = (l,r) := by
  have trigger : ∀ t ∈ (midStep a side s i).2, t.1 = i := (First.burst _ _ _).2
  by_cases eq : x = a.addr i
  · subst x
    simp only [midStep, Function.update_self, complete_arrive]
    exact or_congr Iff.rfl ⟨fun ⟨t,ht,e,h⟩ => ⟨t,ht,congrArg a.addr e,h⟩,
      fun ⟨t,ht,_,h⟩ => ⟨t,ht,trigger _ ht,h⟩⟩
  · have miss : (midStep a side s i).1 x = s x := Function.update_of_ne eq _ _
    rw [miss]
    refine ⟨Or.inl, ?_⟩
    rintro (done | ⟨t,ht,addr,_⟩)
    · exact done
    · exact False.elim (eq (addr.symm.trans (congrArg a.addr (trigger t ht))))

theorem complete_scan (a : Layout u) (side : Fin u → Bool) (s : Bank u)
    (is : List (Fin u)) (x l r : Fin u) :
    Complete (finish a side s is x) l r ↔ Complete (s x) l r ∨
      ∃ t ∈ (midScan a side s is).out, a.addr t.1 = x ∧ t.2 = (l,r) := by
  induction is generalizing s with
  | nil => simp [finish, midScan, Report.zero]
  | cons i is ih =>
    simp only [finish, ih, complete_step, midScan, Report.step, List.mem_append]
    simp only [or_and_right, exists_or, or_assoc]

theorem matched_iff (a : Layout u) (side : Fin u → Bool) (x l r : Fin u) :
    earliest a side x false = some l ∧ earliest a side x true = some r ↔
      ∃ t ∈ (middlePass a side).out, a.addr t.1 = x ∧ t.2 = (l,r) := by
  rw [← final_lane, ← final_lane]
  change Complete (finalBank a side x) l r ↔ _
  rw [finalBank, complete_scan]
  simp [Complete, First.blank, middlePass]

theorem hit_first (a : Layout u) (side : Fin u → Bool) (t : Hit u)
    (mem : t ∈ (middlePass a side).out) :
    earliest a side (a.addr t.1) false = some t.2.1 ∧
      earliest a side (a.addr t.1) true = some t.2.2 :=
  (matched_iff a side _ _ _).mpr ⟨t,mem,rfl,rfl⟩

/-- The stored endpoints of every triple can be checked against the
returned lanes, even after further occurrences of the same key. -/
theorem Result.endpoints (r : Result p a side m) (l : ℕ)
    (hl : l < (middlePass a side).out.length) :
    let t := (middlePass a side).out[l]
    m (slot p (a.addr t.1) false) = m (p.out+3*l+1)+1 ∧
    m (slot p (a.addr t.1) true) = m (p.out+3*l+2)+1 := by
  intro t
  have h := hit_first a side t (List.getElem_mem hl)
  have value : Triple m (p.out+3*l) t := r.hits l hl
  rw [r.first, r.first, h.1, h.2, value.2.1, value.2.2]
  simp [encode]

end CVPRelease.Middle
