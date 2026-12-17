import Mathlib

/-!
# Flattening nested first-minimum scans of independent PMF actions

Values of type `α` carry a score in a linear order `β`.
* `pick a b` keeps the smaller score and keeps the **left** value on ties.
* `scan acts z` runs the independent actions `acts` in order and combines their
  results right-associatively with the fixed fallback value `z`, which always
  competes (also when `acts` is nonempty).
* `block N p` (for `0 < N`) runs `N` fresh copies of `p` and returns their first
  minimum, without fallback.
* `run acts` samples the whole flat list of independent actions (`seqP`) and
  returns the first minimum (`firstMin`, `none` only for the empty list).

Main results
* `fusedMerge_flat` / `fusedMerge_eq` : the fused merge
  `scan [combine (f x) (scan [block N (g x y) | y ∈ ys] z) | x ∈ xs] z`
  equals the first minimum of the flat chronological list `fusedFlat`
  `f x₁, g x₁ y₁ (N times), …, g x₁ yₘ (N times), z, f x₂, …, z, z`.
* `pairMerge_flat` : the same for the merge of the two separate scans
  `combine (scan [f x | x ∈ xs] z) (scan [innerScan x | x ∈ xs] z)`.
* `count_fallback_fusedSlots`, `fusedSlots_getElem_eq_fallback_iff` : exactly
  `xs.length + 1` pure `z` actions, at the indices `i` with
  `(i+1) % (ys.length*N+2) = 0` or `i = xs.length*(ys.length*N+2)`.
* `firstMin_eq_some_iff`, `firstMin_eq_some_iff_getElem`,
  `mem_support_fusedMerge_iff` : the output is the earliest minimizing occurrence.
* `run_drop_repeat`, `run_fusedFlat_prune`, `run_pairFlat_prune` : later pure `z`
  actions after the first pure `z` can be deleted; `first_fallback_must_stay`,
  `first_fallback_needed_nil` : the first one cannot.
* Empty dimensions: `fusedMerge_nil_left`, `fusedFlat_nil_left`,
  `fusedMerge_flat_nil_right`, `pairMerge_nil_left`, `pairFlat_nil_left`, …
-/

namespace CVPRelease.FirstFold

noncomputable section

/-! ## Choice on values and on optional values -/

section Order

variable {α β : Type*} [LinearOrder β] (score : α → β)

/-- Smaller score; the left value wins ties. -/
def pick (a b : α) : α := if score b < score a then b else a

theorem pick_assoc (a b c : α) :
    pick score (pick score a b) c = pick score a (pick score b c) := by
  unfold pick
  split_ifs <;> first | rfl | (exfalso; order)

theorem pick_self (a : α) : pick score a a = a := by simp [pick]

theorem pick_eq_left {a b : α} (h : score a ≤ score b) : pick score a b = a := by
  simp [pick, not_lt.mpr h]

theorem pick_eq_right {a b : α} (h : score b < score a) : pick score a b = b := by
  simp [pick, h]

theorem score_pick_le_left (a b : α) : score (pick score a b) ≤ score a := by
  unfold pick
  split_ifs with h
  · exact h.le
  · exact le_rfl

/-- `pick` lifted to optional values; `none` is the neutral element. -/
def opick : Option α → Option α → Option α
  | none, o => o
  | some a, none => some a
  | some a, some b => some (pick score a b)

@[simp] theorem opick_none_left (o : Option α) : opick score none o = o := rfl
@[simp] theorem opick_some_none (a : α) : opick score (some a) none = some a := rfl
@[simp] theorem opick_some_some (a b : α) :
    opick score (some a) (some b) = some (pick score a b) := rfl
@[simp] theorem opick_none_right (o : Option α) : opick score o none = o := by
  cases o <;> rfl

theorem opick_assoc (o₁ o₂ o₃ : Option α) :
    opick score (opick score o₁ o₂) o₃ = opick score o₁ (opick score o₂ o₃) := by
  rcases o₁ with _ | a <;> rcases o₂ with _ | b <;> rcases o₃ with _ | c <;>
    simp [pick_assoc]

/-- A repeated `z` after an earlier `z` never matters. -/
theorem opick_absorb (z : α) (o₁ o₃ : Option α) :
    opick score (some z) (opick score o₁ (opick score (some z) o₃)) =
      opick score (some z) (opick score o₁ o₃) := by
  simp only [← opick_assoc]
  congr 1
  rcases o₁ with _ | b
  · simp [pick_self]
  · simp only [opick_some_some]
    rw [pick_eq_left score (score_pick_le_left score z b)]

/-! ## First minimum of a list -/

/-- First minimum of a list (`none` for the empty list). -/
def firstMin (l : List α) : Option α := l.foldr (fun a o => opick score (some a) o) none

@[simp] theorem firstMin_nil : firstMin score ([] : List α) = none := rfl

@[simp] theorem firstMin_cons (a : α) (l : List α) :
    firstMin score (a :: l) = opick score (some a) (firstMin score l) := rfl

theorem firstMin_append (l₁ l₂ : List α) :
    firstMin score (l₁ ++ l₂) = opick score (firstMin score l₁) (firstMin score l₂) := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => simp [ih, opick_assoc]

theorem firstMin_eq_none_iff (l : List α) : firstMin score l = none ↔ l = [] := by
  cases l with
  | nil => simp
  | cons a l => cases h : firstMin score l <;> simp [h]

theorem opick_some_firstMin_of_le {a : α} {l : List α} (h : ∀ b ∈ l, score a ≤ score b) :
    opick score (some a) (firstMin score l) = some a := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [firstMin_cons, ← opick_assoc, opick_some_some, pick_eq_left score (h c (by simp))]
    exact ih (fun b hb => h b (by simp [hb]))

theorem opick_firstMin_some_of_lt {a : α} {l : List α} (h : ∀ b ∈ l, score a < score b) :
    opick score (firstMin score l) (some a) = some a := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [firstMin_cons, opick_assoc, ih (fun b hb => h b (by simp [hb])), opick_some_some,
      pick_eq_right score (h c (by simp))]

/-- The first minimum is the earliest minimizing occurrence: strictly smaller than
everything before it and at most everything after it. -/
theorem firstMin_eq_some_iff (l : List α) (a : α) :
    firstMin score l = some a ↔
      ∃ l₁ l₂, l = l₁ ++ a :: l₂ ∧ (∀ b ∈ l₁, score a < score b) ∧
        (∀ b ∈ l₂, score a ≤ score b) := by
  constructor
  · intro h
    induction l generalizing a with
    | nil => simp at h
    | cons c l ih =>
      rw [firstMin_cons] at h
      cases hl : firstMin score l with
      | none =>
        rw [hl, opick_some_none] at h
        obtain rfl := Option.some.inj h
        obtain rfl := (firstMin_eq_none_iff score l).mp hl
        exact ⟨[], [], rfl, by simp, by simp⟩
      | some b =>
        rw [hl, opick_some_some] at h
        obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := ih b hl
        by_cases hcb : score b < score c
        · rw [pick_eq_right score hcb] at h
          obtain rfl := Option.some.inj h
          refine ⟨c :: l₁, l₂, rfl, ?_, h₂⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hcb
          · exact h₁ x hx
        · have hcb' : score c ≤ score b := not_lt.mp hcb
          rw [pick_eq_left score hcb'] at h
          obtain rfl := Option.some.inj h
          refine ⟨[], l₁ ++ b :: l₂, rfl, by simp, ?_⟩
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hcb'.trans (h₁ x hx).le
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact hcb'
            · exact hcb'.trans (h₂ x hx)
  · rintro ⟨l₁, l₂, rfl, h₁, h₂⟩
    rw [firstMin_append, firstMin_cons, opick_some_firstMin_of_le score h₂,
      opick_firstMin_some_of_lt score h₁]

/-- Index form: the output sits at the first index whose score is minimal. -/
theorem firstMin_eq_some_iff_getElem (l : List α) (a : α) :
    firstMin score l = some a ↔ ∃ (i : ℕ) (hi : i < l.length), l[i] = a ∧
      (∀ (j : ℕ) (hj : j < l.length), score a ≤ score l[j]) ∧
      (∀ (j : ℕ) (hj : j < i), score a < score (l[j]'(hj.trans hi))) := by
  rw [firstMin_eq_some_iff]
  constructor
  · rintro ⟨l₁, l₂, rfl, h₁, h₂⟩
    refine ⟨l₁.length, by simp, by simp, ?_, ?_⟩
    · intro j hj
      rcases List.mem_append.mp (List.getElem_mem hj) with h | h
      · exact (h₁ _ h).le
      · rcases List.mem_cons.mp h with h | h
        · exact le_of_eq (congrArg score h).symm
        · exact h₂ _ h
    · intro j hj
      rw [List.getElem_append_left hj]
      exact h₁ _ (List.getElem_mem _)
  · rintro ⟨i, hi, rfl, hle, hlt⟩
    refine ⟨l.take i, l.drop (i + 1), ?_, ?_, ?_⟩
    · rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
    · intro b hb
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      rw [List.getElem_take]
      exact hlt j (by rw [List.length_take] at hj; omega)
    · intro b hb
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_drop hb)
      exact hle j hj

end Order

/-! ## Independent PMF actions -/

section Prob

variable {α β : Type*} [LinearOrder β] (score : α → β)

/-- Run a list of independent actions in order, collecting all results. -/
def seqP : List (PMF α) → PMF (List α)
  | [] => PMF.pure []
  | p :: ps => p.bind fun a => (seqP ps).bind fun l => PMF.pure (a :: l)

/-- First minimum of a flat list of independent actions. -/
def run (acts : List (PMF α)) : PMF (Option α) := (seqP acts).map (firstMin score)

/-- Combine two actions: smaller score, left wins ties. -/
def combine (p q : PMF α) : PMF α :=
  p.bind fun a => q.bind fun b => PMF.pure (pick score a b)

/-- Right-associative scan with a final action `q`. -/
def scanP (acts : List (PMF α)) (q : PMF α) : PMF α := acts.foldr (combine score) q

/-- Right-associative scan with fixed fallback value `z` (always competing). -/
def scan (acts : List (PMF α)) (z : α) : PMF α := scanP score acts (PMF.pure z)

/-- First minimum of `N` fresh copies of `p` (meaningful for `0 < N`), no fallback. -/
def block (N : ℕ) (p : PMF α) : PMF α := scanP score (List.replicate (N - 1) p) p

theorem run_nil : run score ([] : List (PMF α)) = PMF.pure none := by
  simp [run, seqP, PMF.pure_map]

theorem run_cons (p : PMF α) (ps : List (PMF α)) :
    run score (p :: ps) =
      p.bind fun a => (run score ps).bind fun o => PMF.pure (opick score (some a) o) := by
  simp only [run, seqP, PMF.map_bind, PMF.pure_map, PMF.bind_map, firstMin_cons]
  rfl

theorem run_append (l₁ l₂ : List (PMF α)) :
    run score (l₁ ++ l₂) = (run score l₁).bind fun o₁ =>
      (run score l₂).bind fun o₂ => PMF.pure (opick score o₁ o₂) := by
  induction l₁ with
  | nil => simp [run_nil]
  | cons p l ih =>
    simp only [List.cons_append, run_cons, ih, PMF.bind_bind, PMF.pure_bind, opick_assoc]

theorem run_append_congr (M : List (PMF α)) {L L' : List (PMF α)}
    (h : run score L = run score L') : run score (M ++ L) = run score (M ++ L') := by
  rw [run_append, run_append, h]

theorem run_cons_congr (p : PMF α) {L L' : List (PMF α)}
    (h : run score L = run score L') : run score (p :: L) = run score (p :: L') := by
  rw [run_cons, run_cons, h]

theorem run_cons_of_map {p : PMF α} {L : List (PMF α)} (h : p.map some = run score L)
    (R : List (PMF α)) : run score (p :: R) = run score (L ++ R) := by
  rw [run_cons, run_append, ← h, PMF.bind_map]
  rfl

theorem scanP_nil (q : PMF α) : scanP score [] q = q := rfl

theorem scanP_cons (p : PMF α) (ps : List (PMF α)) (q : PMF α) :
    scanP score (p :: ps) q = combine score p (scanP score ps q) := rfl

/-- A scan is the first minimum of its actions followed by the final action. -/
theorem map_some_scanP (acts : List (PMF α)) (q : PMF α) :
    (scanP score acts q).map some = run score (acts ++ [q]) := by
  induction acts with
  | nil =>
    rw [scanP_nil, List.nil_append, run_cons, run_nil]
    simp only [PMF.pure_bind, opick_some_none]
    rw [← PMF.bind_pure_comp]
    rfl
  | cons p ps ih =>
    rw [scanP_cons, List.cons_append, run_cons, ← ih, combine, PMF.map_bind]
    congr 1
    funext a
    rw [PMF.map_bind, PMF.bind_map]
    congr 1
    funext b
    rw [PMF.pure_map]
    rfl

theorem map_some_scan (acts : List (PMF α)) (z : α) :
    (scan score acts z).map some = run score (acts ++ [PMF.pure z]) :=
  map_some_scanP score acts (PMF.pure z)

theorem map_some_block {N : ℕ} (hN : 0 < N) (p : PMF α) :
    (block score N p).map some = run score (List.replicate N p) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [block, Nat.add_sub_cancel, map_some_scanP, List.replicate_succ']

theorem run_map_append_eq_flatMap {ι : Type*} (xs : List ι) (H : ι → PMF α)
    (F : ι → List (PMF α)) (h : ∀ x ∈ xs, (H x).map some = run score (F x))
    (R : List (PMF α)) :
    run score (xs.map H ++ R) = run score (xs.flatMap F ++ R) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.cons_append, run_cons_of_map score (h x (by simp)),
      List.flatMap_cons, List.append_assoc]
    exact run_append_congr score _ (ih fun y hy => h y (by simp [hy]))

/-- Deleting a pure `z` action occurring after an earlier pure `z` action. -/
theorem run_drop_repeat (L₁ M R : List (PMF α)) (z : α) :
    run score (L₁ ++ PMF.pure z :: (M ++ PMF.pure z :: R)) =
      run score (L₁ ++ PMF.pure z :: (M ++ R)) := by
  apply run_append_congr
  simp only [run_cons, run_append, PMF.bind_bind, PMF.pure_bind, opick_absorb]

/-- Deleting all pure `z` actions closing the blocks after a first pure `z`. -/
theorem run_prune_flatMap {ι : Type*} (L₁ : List (PMF α)) (z : α) (ws : List ι)
    (F : ι → List (PMF α)) (M R : List (PMF α)) :
    run score (L₁ ++ PMF.pure z :: (M ++ (ws.flatMap (fun w => F w ++ [PMF.pure z]) ++ R))) =
      run score (L₁ ++ PMF.pure z :: (M ++ (ws.flatMap F ++ R))) := by
  induction ws generalizing M with
  | nil => simp
  | cons w ws ih =>
    have e₁ : M ++ (List.flatMap (fun w => F w ++ [PMF.pure z]) (w :: ws) ++ R) =
        (M ++ F w) ++ PMF.pure z :: (ws.flatMap (fun w => F w ++ [PMF.pure z]) ++ R) := by
      simp
    have e₂ : M ++ (List.flatMap F (w :: ws) ++ R) = (M ++ F w) ++ (ws.flatMap F ++ R) := by
      simp
    rw [e₁, e₂, run_drop_repeat, ih]

end Prob

/-! ## Nested scans and their flat chronological lists -/

section Merge

variable {α β ι κ : Type*} [LinearOrder β] (score : α → β)
  (f : ι → PMF α) (g : ι → κ → PMF α) (xs : List ι) (ys : List κ) (N : ℕ) (z : α)

/-- Inner scan over `ys` of repeated blocks, with fallback `z`. -/
def innerScan (x : ι) : PMF α := scan score (ys.map fun y => block score N (g x y)) z

/-- Fused merge: one outer scan over `xs`, whose action at `x` merges `f x` with the
inner scan at `x`. -/
def fusedMerge : PMF α :=
  scan score (xs.map fun x => combine score (f x) (innerScan score g ys N z x)) z

/-- Merge of the two separate scans over `xs`. -/
def pairMerge : PMF α :=
  combine score (scan score (xs.map f) z) (scan score (xs.map (innerScan score g ys N z)) z)

/-- The `N` fresh actions `g x y` for each `y`, in order. -/
def blockActs (x : ι) : List (PMF α) := ys.flatMap fun y => List.replicate N (g x y)

/-- Flat chronological list of the fused merge. -/
def fusedFlat : List (PMF α) :=
  xs.flatMap (fun x => f x :: (blockActs g ys N x ++ [PMF.pure z])) ++ [PMF.pure z]

/-- Flat chronological list of the pair merge. -/
def pairFlat : List (PMF α) :=
  xs.map f ++ PMF.pure z ::
    (xs.flatMap (fun x => blockActs g ys N x ++ [PMF.pure z]) ++ [PMF.pure z])

/-- Fused flat list keeping only the very first pure `z`. -/
def fusedPruned : List (PMF α) :=
  match xs with
  | [] => [PMF.pure z]
  | x :: xs' => f x :: (blockActs g ys N x ++
      PMF.pure z :: xs'.flatMap (fun x => f x :: blockActs g ys N x))

/-- Pair flat list keeping only the very first pure `z`. -/
def pairPruned : List (PMF α) := xs.map f ++ PMF.pure z :: xs.flatMap (blockActs g ys N)

theorem map_some_innerScan (hN : ys = [] ∨ 0 < N) (x : ι) :
    (innerScan score g ys N z x).map some = run score (blockActs g ys N x ++ [PMF.pure z]) := by
  rw [innerScan, map_some_scan, blockActs]
  exact run_map_append_eq_flatMap score ys _ _
    (fun y hy => map_some_block score (hN.resolve_left (List.ne_nil_of_mem hy)) (g x y)) _

theorem map_some_step (hN : ys = [] ∨ 0 < N) (x : ι) :
    (combine score (f x) (innerScan score g ys N z x)).map some =
      run score (f x :: (blockActs g ys N x ++ [PMF.pure z])) := by
  have h₁ : combine score (f x) (innerScan score g ys N z x) =
      scanP score [f x] (innerScan score g ys N z x) := rfl
  rw [h₁, map_some_scanP, List.singleton_append]
  apply run_cons_congr
  rw [run_cons_of_map score (map_some_innerScan score g ys N z hN x) [], List.append_nil]

/-- Flattening with the weakest hypothesis (`N` matters only when `ys ≠ []`). -/
theorem fusedMerge_flat' (hN : ys = [] ∨ 0 < N) :
    (fusedMerge score f g xs ys N z).map some = run score (fusedFlat f g xs ys N z) := by
  rw [fusedMerge, map_some_scan, fusedFlat]
  exact run_map_append_eq_flatMap score xs _ _
    (fun x _ => map_some_step score f g ys N z hN x) _

/-- **Main flattening theorem** (exact PMF equality, as optional values). -/
theorem fusedMerge_flat (hN : 0 < N) :
    (fusedMerge score f g xs ys N z).map some = run score (fusedFlat f g xs ys N z) :=
  fusedMerge_flat' score f g xs ys N z (Or.inr hN)

theorem pairMerge_flat' (hN : ys = [] ∨ 0 < N) :
    (pairMerge score f g xs ys N z).map some = run score (pairFlat f g xs ys N z) := by
  have h₁ : pairMerge score f g xs ys N z =
      scanP score [scan score (xs.map f) z] (scan score (xs.map (innerScan score g ys N z)) z) :=
    rfl
  rw [h₁, map_some_scanP, List.singleton_append,
    run_cons_of_map score (map_some_scan score (xs.map f) z), List.append_assoc,
    List.singleton_append, pairFlat]
  apply run_append_congr
  apply run_cons_congr
  rw [run_cons_of_map score (map_some_scan score _ z) [], List.append_nil]
  exact run_map_append_eq_flatMap score xs _ _
    (fun x _ => map_some_innerScan score g ys N z hN x) _

theorem pairMerge_flat (hN : 0 < N) :
    (pairMerge score f g xs ys N z).map some = run score (pairFlat f g xs ys N z) :=
  pairMerge_flat' score f g xs ys N z (Or.inr hN)

theorem map_getD_run_eq {p : PMF α} {L : List (PMF α)} (h : p.map some = run score L) :
    p = (seqP L).map (fun l => (firstMin score l).getD z) := by
  have h' := congrArg (PMF.map (fun o : Option α => o.getD z)) h
  rw [PMF.map_comp, run, PMF.map_comp] at h'
  have hid : ((fun o : Option α => o.getD z) ∘ some) = id := by
    funext a; rfl
  rw [hid, PMF.map_id] at h'
  exact h'

/-- **Main flattening theorem** (exact PMF equality on values). -/
theorem fusedMerge_eq (hN : 0 < N) :
    fusedMerge score f g xs ys N z =
      (seqP (fusedFlat f g xs ys N z)).map (fun l => (firstMin score l).getD z) :=
  map_getD_run_eq score z (fusedMerge_flat score f g xs ys N z hN)

theorem pairMerge_eq (hN : 0 < N) :
    pairMerge score f g xs ys N z =
      (seqP (pairFlat f g xs ys N z)).map (fun l => (firstMin score l).getD z) :=
  map_getD_run_eq score z (pairMerge_flat score f g xs ys N z hN)

theorem mem_support_of_map_some_eq {p : PMF α} {L : List (PMF α)}
    (h : p.map some = run score L) (a : α) :
    a ∈ p.support ↔ ∃ l ∈ (seqP L).support, ∃ l₁ l₂, l = l₁ ++ a :: l₂ ∧
      (∀ b ∈ l₁, score a < score b) ∧ (∀ b ∈ l₂, score a ≤ score b) := by
  have hs := congrArg PMF.support h
  simp only [run, PMF.support_map] at hs
  constructor
  · intro ha
    have hm : some a ∈ some '' p.support := ⟨a, ha, rfl⟩
    rw [hs] at hm
    obtain ⟨l, hl, hla⟩ := hm
    exact ⟨l, hl, (firstMin_eq_some_iff score l a).mp hla⟩
  · rintro ⟨l, hl, hdec⟩
    have hm : some a ∈ firstMin score '' (seqP L).support :=
      ⟨l, hl, (firstMin_eq_some_iff score l a).mpr hdec⟩
    rw [← hs] at hm
    obtain ⟨b, hb, hba⟩ := hm
    obtain rfl := Option.some.inj hba
    exact hb

/-- Every possible output of the fused merge is the earliest minimizing occurrence in a
possible joint outcome of the flat list, and conversely. -/
theorem mem_support_fusedMerge_iff (hN : 0 < N) (a : α) :
    a ∈ (fusedMerge score f g xs ys N z).support ↔
      ∃ l ∈ (seqP (fusedFlat f g xs ys N z)).support, ∃ l₁ l₂, l = l₁ ++ a :: l₂ ∧
        (∀ b ∈ l₁, score a < score b) ∧ (∀ b ∈ l₂, score a ≤ score b) :=
  mem_support_of_map_some_eq score (fusedMerge_flat score f g xs ys N z hN) a

theorem mem_support_pairMerge_iff (hN : 0 < N) (a : α) :
    a ∈ (pairMerge score f g xs ys N z).support ↔
      ∃ l ∈ (seqP (pairFlat f g xs ys N z)).support, ∃ l₁ l₂, l = l₁ ++ a :: l₂ ∧
        (∀ b ∈ l₁, score a < score b) ∧ (∀ b ∈ l₂, score a ≤ score b) :=
  mem_support_of_map_some_eq score (pairMerge_flat score f g xs ys N z hN) a

/-! ### Empty dimensions -/

theorem fusedMerge_nil_left : fusedMerge score f g [] ys N z = PMF.pure z := rfl

theorem fusedFlat_nil_left : fusedFlat f g [] ys N z = [PMF.pure z] := by simp [fusedFlat]

theorem blockActs_nil_right (x : ι) : blockActs g [] N x = [] := by simp [blockActs]

theorem fusedFlat_nil_right :
    fusedFlat f g xs [] N z = xs.flatMap (fun x => [f x, PMF.pure z]) ++ [PMF.pure z] := by
  simp [fusedFlat, blockActs]

/-- With `ys = []` no block occurs, so any `N` (even `0`) is allowed. -/
theorem fusedMerge_flat_nil_right :
    (fusedMerge score f g xs [] N z).map some =
      run score (xs.flatMap (fun x => [f x, PMF.pure z]) ++ [PMF.pure z]) := by
  rw [fusedMerge_flat' score f g xs [] N z (Or.inl rfl), fusedFlat_nil_right]

theorem pairMerge_nil_left : pairMerge score f g [] ys N z = PMF.pure z := by
  simp [pairMerge, scan, scanP, combine, pick_self]

theorem pairFlat_nil_left : pairFlat f g [] ys N z = [PMF.pure z, PMF.pure z] := by
  simp [pairFlat]

theorem pairFlat_nil_right :
    pairFlat f g xs [] N z =
      xs.map f ++ PMF.pure z :: (List.replicate xs.length (PMF.pure z) ++ [PMF.pure z]) := by
  have h : ∀ l : List ι, l.flatMap (fun _ => [PMF.pure z]) = List.replicate l.length (PMF.pure z) := by
    intro l
    induction l with
    | nil => rfl
    | cons w l ih => simp [ih, List.replicate_succ]
  simp [pairFlat, blockActs, h]

theorem pairMerge_flat_nil_right :
    (pairMerge score f g xs [] N z).map some =
      run score (xs.map f ++ PMF.pure z ::
        (List.replicate xs.length (PMF.pure z) ++ [PMF.pure z])) := by
  rw [pairMerge_flat' score f g xs [] N z (Or.inl rfl), pairFlat_nil_right]

theorem blockActs_one (x : ι) : blockActs g ys 1 x = ys.map (g x) := by
  unfold blockActs
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.replicate_one] at ih
    simp [ih]

/-! ### Deleting later pure `z` actions -/

theorem run_fusedFlat_prune :
    run score (fusedFlat f g xs ys N z) = run score (fusedPruned f g xs ys N z) := by
  cases xs with
  | nil => rfl
  | cons x xs' =>
    have e : fusedFlat f g (x :: xs') ys N z = (f x :: blockActs g ys N x) ++ PMF.pure z ::
        ([] ++ (xs'.flatMap (fun w => (f w :: blockActs g ys N w) ++ [PMF.pure z]) ++
          [PMF.pure z])) := by
      simp [fusedFlat]
    rw [e, run_prune_flatMap, List.nil_append, run_drop_repeat, List.append_nil]
    simp [fusedPruned]

theorem run_pairFlat_prune :
    run score (pairFlat f g xs ys N z) = run score (pairPruned f g xs ys N z) := by
  have e : pairFlat f g xs ys N z = xs.map f ++ PMF.pure z ::
      ([] ++ (xs.flatMap (fun w => blockActs g ys N w ++ [PMF.pure z]) ++ [PMF.pure z])) := by
    simp [pairFlat]
  rw [e, run_prune_flatMap, List.nil_append, run_drop_repeat, List.append_nil]
  rfl

theorem fusedMerge_flat_pruned (hN : 0 < N) :
    (fusedMerge score f g xs ys N z).map some = run score (fusedPruned f g xs ys N z) := by
  rw [fusedMerge_flat score f g xs ys N z hN, run_fusedFlat_prune]

theorem pairMerge_flat_pruned (hN : 0 < N) :
    (pairMerge score f g xs ys N z).map some = run score (pairPruned f g xs ys N z) := by
  rw [pairMerge_flat score f g xs ys N z hN, run_pairFlat_prune]

/-- The first pure `z` cannot be deleted: with `xs = []` nothing else remains. -/
theorem first_fallback_needed_nil :
    run score ([] : List (PMF α)) ≠ (fusedMerge score f g [] ys N z).map some := by
  rw [run_nil, fusedMerge_nil_left, PMF.pure_map]
  intro h
  have := congrArg (fun p : PMF (Option α) => p none) h
  simp at this

end Merge

/-- The first pure `z` cannot be deleted even for nonempty `xs`: the pruned list
`[f (), z]` is exact, but deleting its `z` changes the distribution. -/
theorem first_fallback_must_stay :
    fusedPruned (fun _ : Unit => PMF.pure (1 : ℕ)) (fun _ _ : Unit => PMF.pure (1 : ℕ))
        [()] [] 1 0 = [PMF.pure 1, PMF.pure 0] ∧
    (fusedMerge (id : ℕ → ℕ) (fun _ : Unit => PMF.pure 1) (fun _ _ : Unit => PMF.pure 1)
        [()] [] 1 0).map some = run id [PMF.pure 1, PMF.pure 0] ∧
    (fusedMerge (id : ℕ → ℕ) (fun _ : Unit => PMF.pure 1) (fun _ _ : Unit => PMF.pure 1)
        [()] [] 1 0).map some ≠ run id [PMF.pure 1] := by
  have h := fusedMerge_flat_pruned (id : ℕ → ℕ) (fun _ : Unit => PMF.pure (1 : ℕ))
    (fun _ _ : Unit => PMF.pure (1 : ℕ)) [()] [] 1 0 Nat.one_pos
  have hp : fusedPruned (fun _ : Unit => PMF.pure (1 : ℕ)) (fun _ _ : Unit => PMF.pure (1 : ℕ))
      [()] [] 1 0 = [PMF.pure 1, PMF.pure 0] := by
    simp [fusedPruned, blockActs]
  rw [hp] at h
  refine ⟨hp, h, ?_⟩
  rw [h]
  simp only [run_cons, run_nil, PMF.pure_bind, opick_some_none, opick_some_some]
  intro h'
  have := congrArg (fun p : PMF (Option ℕ) => p (some 0)) h'
  simp [pick] at this

/-! ## Exact number and locations of the pure `z` actions -/

/-- Labels of the actions in the flat list. -/
inductive Slot (ι κ : Type*) where
  | outer (x : ι)
  | inner (x : ι) (y : κ) (k : ℕ)
  | fallback

namespace Slot

variable {α ι κ : Type*}

/-- The action carried by a slot. -/
def act (f : ι → PMF α) (g : ι → κ → PMF α) (z : α) : Slot ι κ → PMF α
  | outer x => f x
  | inner x y _ => g x y
  | fallback => PMF.pure z

def isFallback : Slot ι κ → Bool
  | fallback => true
  | _ => false

end Slot

section Slots

variable {α ι κ : Type*} (f : ι → PMF α) (g : ι → κ → PMF α) (xs : List ι) (ys : List κ)
  (N : ℕ) (z : α)

def blockSlots (x : ι) : List (Slot ι κ) :=
  ys.flatMap fun y => (List.range N).map (Slot.inner x y)

def fusedSlots : List (Slot ι κ) :=
  xs.flatMap (fun x => Slot.outer x :: (blockSlots ys N x ++ [Slot.fallback])) ++ [Slot.fallback]

def fusedPrunedSlots : List (Slot ι κ) :=
  match xs with
  | [] => [Slot.fallback]
  | x :: xs' => Slot.outer x :: (blockSlots ys N x ++
      Slot.fallback :: xs'.flatMap (fun x => Slot.outer x :: blockSlots ys N x))

theorem fusedFlat_eq_map_slots :
    fusedFlat f g xs ys N z = (fusedSlots xs ys N).map (Slot.act f g z) := by
  simp [fusedFlat, fusedSlots, blockActs, blockSlots, List.map_flatMap, Slot.act,
    Function.comp_def]

theorem fusedPruned_eq_map_slots :
    fusedPruned f g xs ys N z = (fusedPrunedSlots xs ys N).map (Slot.act f g z) := by
  cases xs <;>
    simp [fusedPruned, fusedPrunedSlots, blockActs, blockSlots, List.map_flatMap, Slot.act,
      Function.comp_def]

theorem fallback_not_mem_blockSlots (x : ι) : Slot.fallback ∉ blockSlots ys N x := by
  simp [blockSlots]

theorem countP_blockSlots (x : ι) : (blockSlots ys N x).countP Slot.isFallback = 0 := by
  rw [List.countP_eq_zero]
  intro s hs
  cases s with
  | fallback => exact absurd hs (fallback_not_mem_blockSlots ys N x)
  | _ => simp [Slot.isFallback]

theorem length_blockSlots (x : ι) : (blockSlots ys N x).length = ys.length * N := by
  induction ys with
  | nil => simp [blockSlots]
  | cons y ys ih =>
    simp only [blockSlots, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, List.length_cons] at ih ⊢
    rw [ih]
    ring

theorem fusedSlots_cons (x : ι) :
    fusedSlots (x :: xs) ys N =
      (Slot.outer x :: (blockSlots ys N x ++ [Slot.fallback])) ++ fusedSlots xs ys N := by
  simp [fusedSlots]

/-- Exactly `xs.length + 1` pure `z` actions. -/
theorem count_fallback_fusedSlots :
    (fusedSlots xs ys N).countP Slot.isFallback = xs.length + 1 := by
  induction xs with
  | nil => simp [fusedSlots, Slot.isFallback]
  | cons x xs ih =>
    rw [fusedSlots_cons, List.countP_append, ih]
    simp [List.countP_append, countP_blockSlots, Slot.isFallback]
    omega

theorem length_fusedSlots :
    (fusedSlots xs ys N).length = xs.length * (ys.length * N + 2) + 1 := by
  induction xs with
  | nil => simp [fusedSlots]
  | cons x xs ih =>
    rw [fusedSlots_cons, List.length_append, ih]
    simp [length_blockSlots]
    ring

/-- After the first pure `z` only one remains. -/
theorem count_fallback_fusedPrunedSlots :
    (fusedPrunedSlots xs ys N).countP Slot.isFallback = 1 := by
  cases xs with
  | nil => simp [fusedPrunedSlots, Slot.isFallback]
  | cons x xs' =>
    have h : (xs'.flatMap (fun x => Slot.outer x :: blockSlots ys N x)).countP
        Slot.isFallback = 0 := by
      rw [List.countP_eq_zero]
      intro s hs
      cases s with
      | fallback =>
        simp only [List.mem_flatMap, List.mem_cons] at hs
        obtain ⟨w, _, hw⟩ := hs
        rcases hw with hw | hw
        · cases hw
        · exact absurd hw (fallback_not_mem_blockSlots ys N w)
      | _ => simp [Slot.isFallback]
    simp only [fusedPrunedSlots, List.countP_cons, List.countP_append, countP_blockSlots, h]
    simp [Slot.isFallback]

theorem blockSlots_getElem?_eq_fallback_iff (x : ι) (i : ℕ) :
    (Slot.outer x :: (blockSlots ys N x ++ [Slot.fallback]))[i]? = some Slot.fallback ↔
      i = ys.length * N + 1 := by
  cases i with
  | zero => simp
  | succ j =>
    rw [List.getElem?_cons_succ]
    by_cases hj : j < (blockSlots ys N x).length
    · rw [List.getElem?_append_left hj]
      constructor
      · intro h
        exact absurd (List.mem_of_getElem? h) (fallback_not_mem_blockSlots ys N x)
      · intro h
        rw [length_blockSlots] at hj
        omega
    · rw [List.getElem?_append_right (not_lt.mp hj)]
      rw [length_blockSlots] at hj ⊢
      obtain ⟨t, rfl⟩ : ∃ t, j = ys.length * N + t := ⟨j - ys.length * N, by omega⟩
      rw [Nat.add_sub_cancel_left]
      cases t with
      | zero => simp
      | succ t => simp

/-- Exact locations of the pure `z` actions in the fused flat list. -/
theorem fusedSlots_getElem?_eq_fallback_iff (i : ℕ) (hi : i < (fusedSlots xs ys N).length) :
    (fusedSlots xs ys N)[i]? = some Slot.fallback ↔
      (i + 1) % (ys.length * N + 2) = 0 ∨ i = xs.length * (ys.length * N + 2) := by
  induction xs generalizing i with
  | nil =>
    simp [fusedSlots] at hi ⊢
    subst hi
    simp
  | cons x xs ih =>
    have hblk : (Slot.outer x :: (blockSlots ys N x ++ [Slot.fallback])).length =
        ys.length * N + 2 := by
      simp [length_blockSlots]
    rw [fusedSlots_cons, List.length_append, hblk] at hi
    rw [fusedSlots_cons, List.length_cons, add_mul, one_mul]
    by_cases h : i < ys.length * N + 2
    · rw [List.getElem?_append_left (hblk ▸ h), blockSlots_getElem?_eq_fallback_iff]
      constructor
      · intro h'
        left
        rw [h', Nat.mod_self]
      · rintro (h' | h')
        · by_contra hne
          rw [Nat.mod_eq_of_lt (by omega)] at h'
          omega
        · omega
    · rw [List.getElem?_append_right (by omega), hblk, ih (i - (ys.length * N + 2)) (by omega)]
      have e : i + 1 = (i - (ys.length * N + 2) + 1) + (ys.length * N + 2) := by omega
      rw [e, Nat.add_mod_right]
      omega

theorem fusedSlots_getElem_eq_fallback_iff (i : ℕ) (hi : i < (fusedSlots xs ys N).length) :
    (fusedSlots xs ys N)[i] = Slot.fallback ↔
      (i + 1) % (ys.length * N + 2) = 0 ∨ i = xs.length * (ys.length * N + 2) := by
  rw [← fusedSlots_getElem?_eq_fallback_iff xs ys N i hi, List.getElem?_eq_getElem hi,
    Option.some_inj]

end Slots

end

#print axioms fusedMerge_flat
#print axioms fusedMerge_eq
#print axioms pairMerge_flat
#print axioms mem_support_fusedMerge_iff
#print axioms firstMin_eq_some_iff_getElem
#print axioms run_fusedFlat_prune
#print axioms first_fallback_must_stay
#print axioms fusedSlots_getElem_eq_fallback_iff
#print axioms count_fallback_fusedSlots

end CVPRelease.FirstFold
