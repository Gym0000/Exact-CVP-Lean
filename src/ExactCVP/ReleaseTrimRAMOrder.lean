import ExactCVP.ReleaseTrimRAMCode

/-! Occurrences are indexed by their position in the original list. -/
namespace CVPRelease.TrimRAM
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun)
open Split (IntTable)

open Spec (Coeff Basis)
open CVPBase.Distance (squared)

variable {u n p : ℕ} {c : Params} {f : Fin u → ℤ}

def minimum (f : Fin u → ℤ) : ℤ :=
  if h : 0 < u then Finset.univ.inf' ⟨⟨0,h⟩, Finset.mem_univ _⟩ f else 0

theorem minimum_eq (i : Fin u) (h : ∀ j, f i ≤ f j) : minimum f = f i := by
  rw [minimum, dite_eq_left (Nat.zero_lt_of_lt i.isLt)]
  exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ i))
    (Finset.le_inf' _ _ (fun j _ => h j))

def accept (c : Params) (f : Fin u → ℤ) (i : Fin u) : Bool :=
  decide ((f i - minimum f)*c.q ≤ c.rhs)

def seen (c : Params) (f : Fin u → ℤ) (k : ℕ) : List (Fin u) :=
  ((List.finRange u).take k).filter (accept c f)

def survivors (c : Params) (f : Fin u → ℤ) := seen c f u

def selected (c : Params) (f : Fin u → ℤ) : List (Fin u) :=
  if (survivors c f).length ≤ 2^c.exp then survivors c f else []

theorem seen_step (c : Params) (f : Fin u → ℤ) (i : Fin u) :
    seen c f (i.val+1) = seen c f i.val ++ (if accept c f i then [i] else []) := by
  have h : i.val < (List.finRange u).length := by simp
  have eq : (List.finRange u)[i.val] = i := by rw [List.getElem_finRange]; rfl
  rw [seen, List.take_succ_eq_append_getElem h, eq, List.filter_append, List.filter_cons]
  simp [seen]

theorem seen_le (c : Params) (f : Fin u → ℤ) (k : ℕ) : (seen c f k).length ≤ k :=
  List.length_filter_le .. |>.trans (List.length_take_le ..)

theorem survivors_eq (c : Params) (f : Fin u → ℤ) :
    survivors c f = (List.finRange u).filter (accept c f) := by
  rw [survivors, seen, List.take_of_length_le (by simp)]

theorem selected_sublist (c : Params) (f : Fin u → ℤ) :
    (selected c f).Sublist (survivors c f) := by
  unfold selected
  split
  · exact List.Sublist.refl _
  · exact List.nil_sublist _

theorem selected_le (c : Params) (f : Fin u → ℤ) : (selected c f).length ≤ u :=
  (selected_sublist c f).length_le.trans (seen_le c f u)

theorem chronological (c : Params) (f : Fin u → ℤ) :
    (selected c f).Pairwise (· < ·) := by
  apply List.Pairwise.sublist (selected_sublist c f)
  rw [survivors_eq]
  exact (List.pairwise_lt_finRange u).filter _

/-- No reduction of the margin or relation between q and e is required. -/
structure Represents (c : Params) (A : Basis p n) (t : Fin p → ℚ) (margin : ℚ)
    (xs : List (Coeff n)) (f : Fin xs.length → ℤ) : Prop where
  epos : 0 < c.e
  qpos : 0 < c.q
  fraction : margin = (c.b : ℚ) / c.q
  values : ∀ i, (f i : ℚ) = (c.e : ℚ)^2 * squared A t (xs.get i)

variable {A : Basis p n} {t : Fin p → ℚ} {margin : ℚ} {xs : List (Coeff n)}
  {g : Fin xs.length → ℤ}

theorem Represents.minimum_scaled (h : Represents c A t margin xs g) (hne : xs ≠ []) :
    (minimum g : ℚ) = (c.e : ℚ)^2 * squared A t (CleanList.choose A t xs) := by
  obtain ⟨k, hk, best⟩ := (CleanList.choose_first A t hne).2
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp hk
  let i : Fin xs.length := ⟨k, lt⟩
  have same : xs.get i = CleanList.choose A t xs := eq
  have low (j : Fin xs.length) : g i ≤ g j := by
    have le := (best j.val (xs.get j) (List.getElem?_eq_getElem j.isLt)).1
    have : (g i : ℚ) ≤ g j := by
      rw [h.values, h.values, same]
      exact mul_le_mul_of_nonneg_left le (sq_nonneg _)
    exact_mod_cast this
  rw [minimum_eq i low, h.values, same]

theorem Represents.test (h : Represents c A t margin xs g) (i : Fin xs.length) :
    (g i - minimum g)*c.q ≤ c.rhs ↔
    squared A t (xs.get i) ≤ squared A t (CleanList.choose A t xs) + margin := by
  have ep : 0 < (c.e : ℚ) := by exact_mod_cast h.epos
  have qp : 0 < (c.q : ℚ) := by exact_mod_cast h.qpos
  have nonempty := List.length_pos_iff.mp (Nat.zero_lt_of_lt i.isLt)
  rw [← Int.cast_le (R := ℚ), Int.cast_mul, Int.cast_sub, h.values, h.minimum_scaled nonempty,
    Params.rhs, Int.cast_mul, Int.cast_mul, ← pow_two, ← mul_sub, mul_assoc,
    mul_le_mul_iff_right₀ (pow_pos ep 2), h.fraction, ← le_div_iff₀ qp]
  exact sub_le_iff_le_add'

theorem Represents.trim_eq (h : Represents c A t margin xs g) :
    (survivors c g).map xs.get = CleanList.trim A t margin xs := by
  by_cases hn : xs = []
  · subst xs
    rfl
  rw [survivors_eq, CleanList.trim, (CleanList.choose_first A t hn).1]
  simp only [RationalChart.Exact.add_eq, Tiny.score_eq]
  have eq : xs.filter (fun x => decide
      (squared A t x ≤ squared A t (CleanList.choose A t xs) + margin)) =
      ((List.finRange xs.length).map xs.get).filter (fun x => decide
      (squared A t x ≤ squared A t (CleanList.choose A t xs) + margin)) := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  rw [eq, List.filter_map]
  congr 1
  apply List.filter_congr
  intro i _
  simp only [accept, Function.comp_apply, h.test]

/-- List equality keeps multiplicities even when equal rows occur at different IDs. -/
theorem Represents.checked_eq (h : Represents c A t margin xs g) :
    (selected c g).map xs.get =
      CleanList.checked c.a c.d (CleanList.trim A t margin xs) := by
  rw [← h.trim_eq, CleanList.checked, List.length_map, selected]
  change _ = if (survivors c g).length ≤ 2^c.exp then _ else _
  split <;> rfl

#print axioms Represents.checked_eq
#print axioms chronological
end CVPRelease.TrimRAM
