import ExactCVP.ReleaseWinners

/-!
# Specification of `CVPRelease.Winners.pairs`

For every key occurring in `key : Fin u → ℕ`, `Winners.pairs key score` contains exactly one
pair `(i, j)`: `i` is the last index carrying that key and `j` is the earliest index carrying
that key with minimum score.
-/

namespace CVPRelease.WinnerOrder

open CVPRelease.Winners

variable {u : ℕ} (key : Fin u → ℕ) (score : Fin u → ℤ)

/-! ## Prefix-scan invariants -/

/-- `l` is the last (= largest, for ascending lists) index of `xs` with key `k`. -/
def IsLast (xs : List (Fin u)) (k : ℕ) (l : Fin u) : Prop :=
  l ∈ xs ∧ key l = k ∧ ∀ i ∈ xs, key i = k → i ≤ l

/-- `w` is the earliest index of `xs` with key `k` having minimum score among those. -/
def IsWinner (xs : List (Fin u)) (k : ℕ) (w : Fin u) : Prop :=
  w ∈ xs ∧ key w = k ∧ ∀ i ∈ xs, key i = k → score w ≤ score i ∧ (score w = score i → w ≤ i)

/-- The store after scanning `xs` has no entry for `k` iff `k` does not occur in `xs`. -/
theorem scan_eq_none_iff (xs : List (Fin u)) (k : ℕ) :
    scan key score xs k = none ↔ ∀ i ∈ xs, key i ≠ k := by
  induction xs using List.reverseRecOn with
  | nil => simp [scan_empty, initial]
  | append_singleton xs i ih =>
    by_cases hk : k = key i
    · subst hk
      rw [scan_hit]
      constructor
      · intro h; exact absurd h (Option.some_ne_none _)
      · intro h
        exact absurd rfl (h i (List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl))))
    · rw [scan_miss _ _ _ _ _ hk, ih]
      constructor
      · intro h x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact h x hx
        · rw [List.mem_singleton.1 hx]; exact fun e => hk e.symm
      · intro h x hx
        exact h x (List.mem_append.2 (Or.inl hx))

/-- For a strictly ascending list of indices, a stored cell records the last occurrence
and the earliest minimum-score occurrence of its key. -/
theorem scan_spec : ∀ (xs : List (Fin u)), xs.Pairwise (· < ·) → ∀ (k : ℕ) (c : Cell u),
    scan key score xs k = some c → IsLast key xs k c.last ∧ IsWinner key score xs k c.winner := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil => intro _ k c h; simp [scan_empty, initial] at h
  | append_singleton xs i ih =>
    intro hxs k c h
    rw [List.pairwise_append] at hxs
    obtain ⟨hxs, -, hlt⟩ := hxs
    have hlt' : ∀ x ∈ xs, x < i := fun x hx => hlt x hx i (List.mem_singleton.2 rfl)
    have hi : i ∈ xs ++ [i] := List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl))
    have sub : ∀ x ∈ xs, x ∈ xs ++ [i] := fun x hx => List.mem_append.2 (Or.inl hx)
    have cases' : ∀ x, x ∈ xs ++ [i] → x ∈ xs ∨ x = i := fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (List.mem_singleton.1 hx)
    by_cases hk : k = key i
    · subst hk
      rw [scan_hit] at h
      cases ho : scan key score xs (key i) with
      | none =>
        rw [ho] at h
        have hc : c = fresh i := (Option.some.inj h).symm
        subst hc
        have habs := (scan_eq_none_iff key score xs (key i)).1 ho
        refine ⟨⟨hi, rfl, ?_⟩, ⟨hi, rfl, ?_⟩⟩
        · intro x hx hkx
          rcases cases' x hx with hx | rfl
          · exact absurd hkx (habs x hx)
          · exact le_refl _
        · intro x hx hkx
          rcases cases' x hx with hx | rfl
          · exact absurd hkx (habs x hx)
          · exact ⟨le_refl _, fun _ => le_refl _⟩
      | some c0 =>
        rw [ho] at h
        have hc : c = revise score i (some c0) := (Option.some.inj h).symm
        subst hc
        obtain ⟨-, ⟨hw, hkw, hmin⟩⟩ := ih hxs (key i) c0 ho
        refine ⟨⟨hi, rfl, ?_⟩, ?_⟩
        · intro x hx _
          rcases cases' x hx with hx | rfl
          · exact le_of_lt (hlt' x hx)
          · exact le_refl _
        · show IsWinner key score (xs ++ [i]) (key i)
            (if score i < score c0.winner then i else c0.winner)
          split_ifs with hs
          · refine ⟨hi, rfl, ?_⟩
            intro x hx hkx
            rcases cases' x hx with hx | rfl
            · have hlx := lt_of_lt_of_le hs (hmin x hx hkx).1
              exact ⟨le_of_lt hlx, fun he => absurd he (ne_of_lt hlx)⟩
            · exact ⟨le_refl _, fun _ => le_refl _⟩
          · refine ⟨sub _ hw, hkw, ?_⟩
            intro x hx hkx
            rcases cases' x hx with hx | rfl
            · exact hmin x hx hkx
            · exact ⟨not_lt.1 hs, fun _ => le_of_lt (hlt' _ hw)⟩
    · rw [scan_miss _ _ _ _ _ hk] at h
      obtain ⟨⟨hl, hkl, hlast⟩, ⟨hw, hkw, hmin⟩⟩ := ih hxs k c h
      refine ⟨⟨sub _ hl, hkl, ?_⟩, ⟨sub _ hw, hkw, ?_⟩⟩
      · intro x hx hkx
        rcases cases' x hx with hx | rfl
        · exact hlast x hx hkx
        · exact absurd hkx.symm hk
      · intro x hx hkx
        rcases cases' x hx with hx | rfl
        · exact hmin x hx hkx
        · exact absurd hkx.symm hk

/-! ### Prefixes of `List.finRange u` -/

theorem mem_take_finRange {n : ℕ} {i : Fin u} :
    i ∈ (List.finRange u).take n ↔ i.val < n := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨m, hm, rfl⟩
    simp only [List.length_take, List.length_finRange, lt_min_iff] at hm
    simp [List.getElem_take, List.getElem_finRange, hm.1]
  · intro h
    refine ⟨i.val, ?_, ?_⟩
    · simp [List.length_take, List.length_finRange, h, i.isLt]
    · simp [List.getElem_take, List.getElem_finRange]

theorem pairwise_take_finRange (n : ℕ) : ((List.finRange u).take n).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange u).sublist (List.take_sublist _ _)

/-- Prefix scan: no entry for `k` iff no index below `n` has key `k`. -/
theorem prefix_none_iff (n : ℕ) (k : ℕ) :
    scan key score ((List.finRange u).take n) k = none ↔ ∀ i : Fin u, i.val < n → key i ≠ k := by
  rw [scan_eq_none_iff]
  simp only [mem_take_finRange]

/-- Prefix scan: an entry for `k` records the last index below `n` with key `k` and the
earliest minimum-score index below `n` with key `k`. -/
theorem prefix_some (n : ℕ) (k : ℕ) (c : Cell u)
    (h : scan key score ((List.finRange u).take n) k = some c) :
    (c.last.val < n ∧ key c.last = k ∧ ∀ i : Fin u, i.val < n → key i = k → i ≤ c.last) ∧
    (c.winner.val < n ∧ key c.winner = k ∧ ∀ i : Fin u, i.val < n → key i = k →
      score c.winner ≤ score i ∧ (score c.winner = score i → c.winner ≤ i)) := by
  obtain ⟨⟨hl, hkl, hlast⟩, ⟨hw, hkw, hmin⟩⟩ :=
    scan_spec key score _ (pairwise_take_finRange n) k c h
  refine ⟨⟨mem_take_finRange.1 hl, hkl, fun i hi => hlast i (mem_take_finRange.2 hi)⟩,
    ⟨mem_take_finRange.1 hw, hkw, fun i hi => hmin i (mem_take_finRange.2 hi)⟩⟩

/-! ### The full scan -/

theorem full_none_iff (k : ℕ) :
    scan key score (List.finRange u) k = none ↔ ∀ i : Fin u, key i ≠ k := by
  rw [scan_eq_none_iff]
  simp only [List.mem_finRange, true_implies]

theorem full_some (k : ℕ) (c : Cell u) (h : scan key score (List.finRange u) k = some c) :
    (key c.last = k ∧ ∀ i : Fin u, key i = k → i ≤ c.last) ∧
    (key c.winner = k ∧ ∀ i : Fin u, key i = k →
      score c.winner ≤ score i ∧ (score c.winner = score i → c.winner ≤ i)) := by
  obtain ⟨⟨_, hkl, hlast⟩, ⟨_, hkw, hmin⟩⟩ :=
    scan_spec key score _ (List.pairwise_lt_finRange u) k c h
  exact ⟨⟨hkl, fun i => hlast i (List.mem_finRange i)⟩,
    ⟨hkw, fun i => hmin i (List.mem_finRange i)⟩⟩

/-! ## `pick` and `pairs` -/

theorem pick_eq_some {s : Store u} {a : Fin u} {p : Fin u × Fin u} :
    pick key s a = some p ↔ ∃ c, s (key a) = some c ∧ a = c.last ∧ p = (a, c.winner) := by
  unfold pick
  cases h : s (key a) with
  | none => simp
  | some c =>
    by_cases ha : a = c.last
    · simp [ha, eq_comm]
    · simp [ha]

theorem pick_fst {s : Store u} {a : Fin u} {p : Fin u × Fin u} (h : pick key s a = some p) :
    p.1 = a := by
  obtain ⟨c, _, _, rfl⟩ := (pick_eq_some key).1 h
  rfl

theorem pairs_eq : Winners.pairs key score =
    (List.finRange u).filterMap (pick key (scan key score (List.finRange u))) := rfl

theorem mem_pairs_iff_pick {p : Fin u × Fin u} :
    p ∈ Winners.pairs key score ↔ ∃ a, pick key (scan key score (List.finRange u)) a = some p := by
  rw [pairs_eq, List.mem_filterMap]
  simp only [List.mem_finRange, true_and]

/-! ## Main specification -/

/-- Complete characterization of the output pairs. -/
theorem mem_iff {i j : Fin u} :
    (i, j) ∈ Winners.pairs key score ↔
      key i = key j ∧ ∀ k, key k = key i →
        k ≤ i ∧ score j ≤ score k ∧ (score j = score k → j ≤ k) := by
  rw [mem_pairs_iff_pick]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨c, hc, hac, hp⟩ := (pick_eq_some key).1 ha
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    obtain ⟨⟨_, hlast⟩, ⟨hkw, hmin⟩⟩ := full_some key score _ c hc
    refine ⟨hkw.symm, fun k hk => ⟨?_, hmin k hk⟩⟩
    rw [hac]
    exact hlast k hk
  · rintro ⟨hij, hall⟩
    cases hS : scan key score (List.finRange u) (key i) with
    | none => exact absurd rfl ((full_none_iff key score (key i)).1 hS i)
    | some c =>
      obtain ⟨⟨hkl, hlast⟩, ⟨hkw, hmin⟩⟩ := full_some key score _ c hS
      have hl : c.last = i := le_antisymm (hall c.last hkl).1 (hlast i rfl)
      have h1 := hmin j hij.symm
      have h2 := (hall c.winner hkw).2
      have hs : score c.winner = score j := le_antisymm h1.1 h2.1
      have hw : c.winner = j := le_antisymm (h1.2 hs) (h2.2 hs.symm)
      exact ⟨i, (pick_eq_some key).2 ⟨c, hS, hl.symm, by rw [hw]⟩⟩

/-- Both coordinates of an output pair carry the same key. -/
theorem key_snd {p : Fin u × Fin u} (h : p ∈ Winners.pairs key score) : key p.2 = key p.1 :=
  ((mem_iff key score).1 h).1.symm

/-- The output is strictly ascending in the first coordinate. -/
theorem ordered : (Winners.pairs key score).Pairwise (fun p q => p.1 < q.1) := by
  rw [pairs_eq, List.pairwise_filterMap]
  refine (List.pairwise_lt_finRange u).imp ?_
  intro a b hab p hp q hq
  rw [pick_fst key hp, pick_fst key hq]
  exact hab

theorem ordered_fst : ((Winners.pairs key score).map Prod.fst).Pairwise (· < ·) :=
  List.pairwise_map.2 (ordered key score)

/-- Coverage: every occurring key has an output pair. -/
theorem cover (a : Fin u) : ∃ i j, (i, j) ∈ Winners.pairs key score ∧ key i = key a := by
  cases hS : scan key score (List.finRange u) (key a) with
  | none => exact absurd rfl ((full_none_iff key score (key a)).1 hS a)
  | some c =>
    obtain ⟨⟨hkl, _⟩, _⟩ := full_some key score _ c hS
    refine ⟨c.last, c.winner, (mem_pairs_iff_pick key score).2 ⟨c.last, ?_⟩, hkl⟩
    exact (pick_eq_some key).2 ⟨c, by rw [hkl]; exact hS, rfl, rfl⟩

/-- Uniqueness: at most one output pair per key. -/
theorem unique {i j i' j' : Fin u} (h : (i, j) ∈ Winners.pairs key score)
    (h' : (i', j') ∈ Winners.pairs key score) (hk : key i = key i') : i = i' ∧ j = j' := by
  obtain ⟨hij, hall⟩ := (mem_iff key score).1 h
  obtain ⟨hij', hall'⟩ := (mem_iff key score).1 h'
  refine ⟨le_antisymm (hall' i hk).1 (hall i' hk.symm).1, ?_⟩
  have h1 := hall j' (by rw [← hij', hk])
  have h2 := hall' j (by rw [← hij, hk])
  have hs : score j = score j' := le_antisymm h1.2.1 h2.2.1
  exact le_antisymm (h1.2.2 hs) (h2.2.2 hs.symm)

/-- The keys of the output pairs are pairwise distinct. -/
theorem keys_nodup : ((Winners.pairs key score).map (fun p => key p.1)).Nodup := by
  refine List.pairwise_map.2 ((ordered key score).imp_of_mem ?_)
  intro p q hp hq hlt hkey
  obtain ⟨hpq, -⟩ := unique key score hp hq hkey
  exact absurd hpq (ne_of_lt hlt)

/-- The keys of the output are exactly the occurring keys. -/
theorem keys_toFinset :
    ((Winners.pairs key score).map (fun p => key p.1)).toFinset = Finset.univ.image key := by
  ext x
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, _, rfl⟩
    exact ⟨p.1, rfl⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨i, j, hij, hk⟩ := cover key score a
    exact ⟨(i, j), hij, hk⟩

/-- One output per distinct key. -/
theorem length_pairs : (Winners.pairs key score).length = (Finset.univ.image key).card := by
  rw [← keys_toFinset, List.toFinset_card_of_nodup (keys_nodup key score), List.length_map]

theorem pairs_eq_nil_iff : Winners.pairs key score = [] ↔ u = 0 := by
  rw [← List.length_eq_zero_iff, length_pairs, Finset.card_eq_zero, Finset.image_eq_empty,
    Finset.univ_eq_empty_iff, Fin.isEmpty_iff]

/-! ## Tests -/

section Tests

/-- Duplicate keys and score ties. -/
def tKey : Fin 6 → ℕ := ![7, 3, 7, 3, 7, 9]
def tScore : Fin 6 → ℤ := ![2, -1, 0, -1, 0, 5]

example : Winners.pairs tKey tScore = [(3, 1), (4, 2), (5, 5)] := by decide

example : ((4 : Fin 6), (2 : Fin 6)) ∈ Winners.pairs tKey tScore :=
  (mem_iff tKey tScore).2 (by decide)

example : ((4 : Fin 6), (4 : Fin 6)) ∉ Winners.pairs tKey tScore := by
  rw [mem_iff]; decide

example : (Winners.pairs tKey tScore).length = 3 := by
  rw [length_pairs]; decide

/-- All keys equal, all scores tied: the winner is index 0, the last index is 3. -/
example : Winners.pairs (fun _ : Fin 4 => 5) (fun _ => (0 : ℤ)) = [(3, 0)] := by decide

/-- Empty arrays. -/
example (key : Fin 0 → ℕ) (score : Fin 0 → ℤ) : Winners.pairs key score = [] := rfl

example (key : Fin 0 → ℕ) (score : Fin 0 → ℤ) : Winners.pairs key score = [] :=
  (pairs_eq_nil_iff key score).2 rfl

end Tests

#print axioms mem_iff
#print axioms ordered
#print axioms cover
#print axioms unique
#print axioms length_pairs
#print axioms prefix_none_iff
#print axioms prefix_some

end CVPRelease.WinnerOrder
