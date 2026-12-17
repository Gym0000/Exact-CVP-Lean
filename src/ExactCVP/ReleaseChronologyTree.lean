import ExactCVP.ReleaseChronologyMiddle
import ExactCVP.ReleaseChronologyRoot

/-!
# Indexed fixed-height evaluation

The per-level index builders may choose unrelated numberings. The local
correctness hypothesis concerns only the vectors actually presented to them.
The cost trace records the number of input transitions at each level, in
peeling order, ending with the (possibly early-stopped) root.
-/

namespace CVPRelease.Chronology

open CVP.PairStream

variable {m : ℕ} {κ α β : Type*}

/-- The argument to the middle indexer is the remaining middle depth
after this pass. Root keys and middle keys have different types. -/
structure Plan (m : ℕ) (κ : Type*) where
  middle : ℕ → Indexer (MidKey m κ)
  top : Indexer (RootKey m κ)

structure Plan.Good (P : Plan m κ) : Prop where
  middle : ∀ n, Correct (P.middle n)
  top : Correct P.top

def firstPlan [DecidableEq κ] : Plan m κ := ⟨fun _ => byFirst, byFirst⟩

theorem firstPlan_good [DecidableEq κ] : (firstPlan (m := m) (κ := κ)).Good :=
  ⟨fun _ => byFirst_correct, byFirst_correct⟩

/-- `levels` counts actual transitions from the outermost pass to the root. -/
structure Evaluation (β : Type*) where
  out : List β
  levels : List ℕ
  partners : ℕ

def Evaluation.map (f : α → β) (r : Evaluation α) : Evaluation β :=
  ⟨r.out.map f, r.levels, r.partners⟩

def Evaluation.visits (r : Evaluation β) : ℕ := r.levels.sum + r.partners

/-- Per-level accounting includes the exact cost of the last, possibly
partial burst. The root may use fewer events than it receives. -/
structure Budget (r : Evaluation β) (n u B : ℕ) : Prop where
  height : r.levels.length = n + 1
  per_level : ∀ c ∈ r.levels, c ≤ u
  decreasing : r.levels.Pairwise (· ≥ ·)
  reads : r.partners = r.out.length
  quota : r.partners ≤ B

theorem Budget.total {r : Evaluation β} {n u B : ℕ} (h : Budget r n u B) :
    r.visits ≤ (n + 1) * u + B := by
  have bound (cs : List ℕ) (hc : ∀ c ∈ cs, c ≤ u) : cs.sum ≤ cs.length * u := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp hc
      rw [List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ u]
      exact Nat.add_le_add h1 (ih h2)
  have hs := bound r.levels h.per_level
  rw [h.height] at hs
  exact Nat.add_le_add hs h.quota

variable (R : Rules α κ)

/-- Decode just the emitted pairs and forward their remaining routes. -/
def regroupLayer (index : Indexer (MidKey m κ)) (xs : List (Record m α)) :
    Report (Record m α) :=
  let v := columns (entries R xs)
  let r := middlePass (index v.key) v.side
  r.map (forward R ∘ decode v.key v.value)

def regroupRoot (index : Indexer (RootKey m κ)) (B : ℕ) (xs : List (Record m α)) :
    Report (Edge m α κ) :=
  let v := columns (xs.map (direct R))
  let r := rootPass (index v.key) v.side B
  r.map (decode v.key v.value)

theorem regroupLayer_exact [DecidableEq κ] (index : Indexer (MidKey m κ))
    (xs : List (Record m α)) (h : (index (keys (entries R xs))).Exact (keys (entries R xs))) :
    (regroupLayer R index xs).out = layer R xs := by
  simp only [regroupLayer, Report.map, ← List.map_map]
  exact congrArg (List.map (forward R)) (middle_decoded _ _ h)

theorem regroupRoot_exact [DecidableEq κ] (index : Indexer (RootKey m κ))
    (B : ℕ) (xs : List (Record m α))
    (h : (index (keys (xs.map (direct R)))).Exact (keys (xs.map (direct R)))) :
    (regroupRoot R index B xs).out =
      (run (keyed (root id)) (fun _ => empty) (xs.map (direct R))).2.take B :=
  root_decoded _ _ h B

theorem regroupLayer_visits (index : Indexer (MidKey m κ)) (xs : List (Record m α)) :
    let r := regroupLayer R index xs
    r.out.length ≤ r.events ∧ r.events ≤ xs.length ∧ r.partners = 0 := by
  obtain ⟨he, hp, hl⟩ := middlePass_visits (index (keys (entries R xs))) (sides (entries R xs))
  simp only [regroupLayer, Report.map, List.length_map]
  exact ⟨hl.trans_eq he.symm, he.trans_le (List.length_filterMap_le _ _), hp⟩

theorem regroupRoot_visits (index : Indexer (RootKey m κ)) (B : ℕ) (xs : List (Record m α)) :
    let r := regroupRoot R index B xs
    r.events ≤ xs.length ∧ r.partners = r.out.length ∧ r.partners ≤ B := by
  obtain ⟨he, hp, hb, _⟩ := rootPass_visits (index (keys (xs.map (direct R))))
    (sides (xs.map (direct R))) B
  simp only [regroupRoot, Report.map, List.length_map] at he ⊢
  exact ⟨he, hp, hb⟩

variable (P : Plan m κ)

/-- Process exactly `n` middle levels followed by a single capped root. -/
def peel (B : ℕ) : ℕ → List (Record m α) → Evaluation (Edge m α κ)
  | 0, xs =>
    let r := regroupRoot R P.top B xs
    ⟨r.out, [r.events], r.partners⟩
  | n + 1, xs =>
    let p := regroupLayer R (P.middle n) xs
    let r := peel B n p.out
    ⟨r.out, p.events :: r.levels, p.partners + r.partners⟩

/-- Only the actual keys on the successive inputs need to be indexed correctly. -/
def IndexedOn : ℕ → List (Record m α) → Prop
  | 0, xs =>
    let k := keys (xs.map (direct R))
    (P.top k).Exact k
  | n + 1, xs =>
    let k := keys (entries R xs)
    (P.middle n k).Exact k ∧ IndexedOn n (regroupLayer R (P.middle n) xs).out

theorem Plan.Good.indexed (h : P.Good) (n : ℕ) (xs : List (Record m α)) :
    IndexedOn R P n xs := by
  induction n generalizing xs with
  | zero => exact h.top _
  | succ n ih => exact ⟨h.middle n _, ih _⟩

/-- Exact ordered edge equality, even when the cutoff splits one burst. -/
theorem peel_exact [DecidableEq κ] (B n : ℕ) (xs : List (Record m α))
    (hi : IndexedOn R P n xs) (depth : ∀ p ∈ xs, p.inner.length = n) :
    (peel R P B n xs).out = (run (push R id) initial xs).2.take B := by
  induction n generalizing xs with
  | zero =>
    rw [online_eq_layers R 0 xs depth, layers]
    exact regroupRoot_exact R P.top B xs hi
  | succ n ih =>
    rw [IndexedOn] at hi
    obtain ⟨h, ht⟩ := hi
    have e := regroupLayer_exact R (P.middle n) xs h
    rw [e] at ht
    rw [peel, routed_layer R n xs depth]
    simp only [e]
    exact ih _ ht (layer_depth R n xs depth)

theorem peel_visits (B n : ℕ) (xs : List (Record m α)) :
    Budget (peel R P B n xs) n xs.length B := by
  induction n generalizing xs with
  | zero =>
    obtain ⟨he, hp, hb⟩ := regroupRoot_visits R P.top B xs
    rw [peel]
    exact ⟨rfl, by simpa using he, by simp, hp, hb⟩
  | succ n ih =>
    let p := regroupLayer R (P.middle n) xs
    obtain ⟨hl, he, hp⟩ := regroupLayer_visits R (P.middle n) xs
    have ht := ih p.out
    have each : ∀ c ∈ (peel R P B n p.out).levels, c ≤ p.events :=
      fun c hc => (ht.per_level c hc).trans hl
    rw [peel]
    refine ⟨congrArg Nat.succ ht.height, ?_, List.pairwise_cons.mpr ⟨each, ht.decreasing⟩,
      ?_, ?_⟩
    · exact List.forall_mem_cons.mpr ⟨he, fun c hc => (each c hc).trans he⟩
    · simpa only [hp, Nat.zero_add] using ht.reads
    · simpa only [hp, Nat.zero_add] using ht.quota

/-- The executable simulation. Only the input prefix of length at most T
is indexed, and B is enforced inside the root partner loop. -/
def regroup (n T B : ℕ) (xs : List (Record m α)) : Evaluation α :=
  (peel R P B n (xs.take T)).map (emit R)

theorem regroup_exact [DecidableEq κ] (n T B : ℕ) (xs : List (Record m α))
    (hi : IndexedOn R P n (xs.take T))
    (depth : ∀ p ∈ xs.take T, p.inner.length = n) :
    (regroup R P n T B xs).out = capped R T B xs := by
  rw [capped_exact]
  simp only [regroup, Evaluation.map, peel_exact R P B n _ hi depth, List.map_take, outputs]

/-- Independent of correctness of the index builder, route uniformity,
bucket sizes, key multiplicities and the input or output quotas. -/
theorem regroup_visits (n T B : ℕ) (xs : List (Record m α)) :
    Budget (regroup R P n T B xs) n (min T xs.length) B := by
  have h := peel_visits R P B n (xs.take T)
  rw [List.length_take] at h
  exact ⟨h.height, h.per_level, h.decreasing, h.reads.trans (List.length_map (f := emit R)).symm, h.quota⟩

end CVPRelease.Chronology
