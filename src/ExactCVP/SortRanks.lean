import ExactCVP.Base
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

variable {u : ℕ}

/-- Number of occurrences of c in the first i source positions. -/
def sortSeen (f : Fin u → ℕ) (i c : ℕ) : ℕ :=
  (((List.finRange u).take i).filter fun k => f k == c).length

theorem sortSeen_zero (f : Fin u → ℕ) (c : ℕ) : sortSeen f 0 c = 0 := by
  simp [sortSeen]

theorem sortSeen_all (f : Fin u → ℕ) (c : ℕ) : sortSeen f u c = (ids f c).length := by
  unfold sortSeen ids
  rw [List.take_of_length_le (by simp)]

theorem sortSeen_le (f : Fin u → ℕ) (i c : ℕ) : sortSeen f i c ≤ i :=
  (List.length_filter_le ..).trans (by simp)

theorem sortSeen_succ (f : Fin u → ℕ) (i : Fin u) (c : ℕ) :
    sortSeen f (i.val+1) c = sortSeen f i.val c + if f i = c then 1 else 0 := by
  have h : i.val < (List.finRange u).length := by simp
  unfold sortSeen
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  by_cases eq : f i = c <;> simp [eq]

theorem sortSeen_mono (f : Fin u → ℕ) (c : ℕ) {j k : ℕ} (le : j ≤ k) (hi : k ≤ u) :
    sortSeen f j c ≤ sortSeen f k c := by
  induction le with
  | refl => exact le_rfl
  | @step k _ ih =>
    exact (ih (by omega)).trans (by rw [sortSeen_succ f ⟨k, hi⟩ c]; exact Nat.le_add_right ..)

/-- Number of source positions with strictly smaller key. -/
def sortStart (f : Fin u → ℕ) (c : ℕ) : ℕ :=
  ((List.finRange u).filter fun i => f i < c).length

theorem sortStart_zero (f : Fin u → ℕ) : sortStart f 0 = 0 := by simp [sortStart]

theorem sortStart_le (f : Fin u → ℕ) (c : ℕ) : sortStart f c ≤ u :=
  (List.length_filter_le ..).trans_eq List.length_finRange

theorem sortStart_succ (f : Fin u → ℕ) (c : ℕ) :
    sortStart f (c+1) = sortStart f c + (ids f c).length := by
  unfold sortStart ids
  induction List.finRange u with
  | nil => simp
  | cons a xs ih =>
    simp only [List.filter_cons, decide_eq_true_eq, beq_iff_eq]
    split <;> split <;> split <;> simp_all only [List.length_cons] <;> omega

theorem sortStart_mono (f : Fin u → ℕ) {a b : ℕ} (h : a ≤ b) :
    sortStart f a ≤ sortStart f b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [sortStart_succ]; omega

/-- Unique destination of i, ordered first by key and then by source index. -/
def sortPos (f : Fin u → ℕ) (i : Fin u) : ℕ :=
  sortStart f (f i) + sortSeen f i.val (f i)

theorem sortPos_inside (f : Fin u → ℕ) (i : Fin u) :
    sortStart f (f i) ≤ sortPos f i ∧ sortPos f i < sortStart f (f i+1) := by
  have bound := sortSeen_mono f (f i) i.isLt le_rfl
  rw [sortSeen_succ f i, ite_eq_left rfl, sortSeen_all] at bound
  unfold sortPos
  rw [sortStart_succ]
  omega

theorem sortPos_lt (f : Fin u → ℕ) (i : Fin u) : sortPos f i < u :=
  (sortPos_inside f i).2.trans_le (sortStart_le ..)

theorem sortPos_injective (f : Fin u → ℕ) : Function.Injective (sortPos f) := by
  intro i j eq
  obtain ⟨il, ir⟩ := sortPos_inside f i
  obtain ⟨jl, jr⟩ := sortPos_inside f j
  have same : f i = f j := by
    rcases lt_trichotomy (f i) (f j) with h | h | h
    · have := sortStart_mono f (show f i+1 ≤ f j from h)
      omega
    · exact h
    · have := sortStart_mono f (show f j+1 ≤ f i from h)
      omega
  have strict {a b : Fin u} (lt : a.val < b.val) (cat : f a = f b) :
      sortPos f a < sortPos f b := by
    have next := sortSeen_mono f (f a) lt b.isLt.le
    rw [sortSeen_succ f a, ite_eq_left rfl] at next
    unfold sortPos
    rw [← cat]
    omega
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact False.elim ((strict h same).ne eq)
  · exact Fin.ext h
  · exact False.elim ((strict h same.symm).ne eq.symm)

/-- In a filtered finRange, the rank of each retained item counts exactly
    the earlier items with that key. -/
theorem sortRank_id (f : Fin u → ℕ) (c : ℕ) (i : Fin (ids f c).length) :
    let j := (ids f c).get i
    f j = c ∧ sortSeen f j.val c = i.val := by
  let vals := List.finRange u
  let keep (k : Fin u) := f k == c
  let bucket := vals.filter keep
  let j : Fin u := bucket[i.val]'i.isLt
  have kept : f j = c := beq_iff_eq.mp (List.mem_filter.mp (List.getElem_mem i.isLt)).2
  have hj : vals[j.val]'(by simp [vals]) = j := by simp [vals]
  let pre := (vals.take j.val).filter keep
  let post := (vals.drop (j.val+1)).filter keep
  have parts : bucket = pre ++ j :: post := by
    have sep := List.take_append_drop j.val vals
    rw [List.drop_eq_getElem_cons (by simp [vals] : j.val < vals.length), hj] at sep
    change vals.filter keep = _
    conv_lhs => rw [← sep]
    simp [pre, post, keep, kept]
  have uniq : bucket.Nodup := (List.nodup_finRange u).filter keep
  have hi : pre.length < bucket.length := by rw [parts]; simp
  have atPre : bucket[pre.length] = j := by simp [parts]
  have idx := uniq.getElem_inj_iff (i := pre.length) (j := i.val) (hi := hi) (hj := i.isLt)
  exact ⟨kept, idx.mp (atPre.trans (show bucket[i.val]'i.isLt = j from rfl).symm)⟩

end Pilot.B
