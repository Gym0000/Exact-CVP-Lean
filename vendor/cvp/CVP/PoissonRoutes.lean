module

public import CVP.PoissonIndependence

/-!
# Route laws in the online tree's own record type

The depth is k + 1, counting the root digit. The list of inner digits is
in leaf-to-root order. Attach a new root by appending the old root to
the inner path. Removing it never sorts or deduplicates records.
-/

@[expose] public section
noncomputable section

namespace CVP.Poisson

open PairStream PairMoments
open scoped NNReal ENNReal

variable {α β γ : Type*} {m : ℕ}

theorem iid_map (p : PMF α) (n : ℕ) (f : α → β) :
    iid (p.map f) n = (iid p n).map (List.map f) := by
  induction n with
  | zero => rw [iid, iid, PMF.pure_map]; rfl
  | succ n ih =>
    simp only [iid, PMF.bind_map, PMF.map_bind, ih, PMF.map_comp, Function.comp_def,
      List.map_cons]

theorem stream_map (r : ℝ≥0) (p : PMF α) (f : α → β) :
    stream r (p.map f) = (stream r p).map (List.map f) := by
  unfold stream
  rw [PMF.map_bind]
  exact congrArg (count r).bind (funext fun n => iid_map p n f)

theorem iid_forall (p : PMF α) (test : α → Prop) (hp : ∀ x ∈ p.support, test x)
    (n : ℕ) (xs : List α) (h : xs ∈ (iid p n).support) : ∀ x ∈ xs, test x := by
  induction n generalizing xs with
  | zero =>
    rw [iid, PMF.mem_support_pure_iff] at h
    simp [h]
  | succ n ih =>
    rw [iid, PMF.mem_support_bind_iff] at h
    obtain ⟨a, ha, hb⟩ := h
    obtain ⟨ys, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hb
    exact List.forall_mem_cons.mpr ⟨hp a ha, ih _ hy⟩

private theorem map_inj (p : PMF α) (f : α → β) (hf : Function.Injective f) (x : α) :
    p.map f (f x) = p x := by
  rw [PMF.map_apply, tsum_eq_single x]
  · exact ite_eq_left rfl
  · exact fun y h => ite_eq_right (fun e => h (hf e).symm)

def baseRecord (z : Digit m × α) : Record m α := ⟨z.1, [], z.2⟩

def attach (z : Digit m × Record m α) : Record m α :=
  ⟨z.1, z.2.inner ++ [z.2.rootDigit], z.2.value⟩

def peel (x : Record m α) : Option (Digit m × Record m α) :=
  match x.inner.reverse with
  | [] => none
  | d :: ds => some (x.rootDigit, ⟨d, ds.reverse, x.value⟩)

@[simp] theorem peel_attach (z : Digit m × Record m α) : peel (attach z) = some z := by
  simp [attach, peel]

private theorem attach_injective :
    Function.Injective (attach : Digit m × Record m α → Record m α) := by
  intro x y h
  simpa only [peel_attach, Option.some.injEq] using congrArg peel h

/-- At depth one the root receives a single datum from each leaf arrival. -/
def leafLists (xs : List (Record m α)) : Digit m → List α :=
  split (xs.map fun p => (p.rootDigit, p.value))

/-- At greater depths the child receives the remaining route and the
original value, in exactly the order in which they arrived. -/
def children (xs : List (Record m α)) : Digit m → List (Record m α) :=
  split (xs.filterMap peel)

@[simp] theorem children_attach (xs : List (Digit m × Record m α)) :
    children (xs.map attach) = split xs := by
  simp [children, List.filterMap_map]

@[simp] theorem leafLists_base (xs : List (Digit m × α)) :
    leafLists (xs.map baseRecord) = split xs := by
  rw [leafLists, List.map_map]
  have e : ((fun q : Record m α => (q.rootDigit, q.value)) ∘ baseRecord) = id := rfl
  rw [e, List.map_id]

variable [NeZero m]

/-- Each digit is independent and uniform over all m groups and two sides. -/
def routed (m : ℕ) [NeZero m] (p : PMF α) : ℕ → PMF (Record m α)
  | 0 => (tagged (Digit m) p).map baseRecord
  | k + 1 => (tagged (Digit m) (routed m p k)).map attach

theorem routed_depth (p : PMF α) (k : ℕ) (x : Record m α)
    (hx : x ∈ (routed m p k).support) : x.inner.length = k := by
  induction k generalizing x with
  | zero =>
    rw [routed, PMF.mem_support_map_iff] at hx
    obtain ⟨_, _, rfl⟩ := hx
    rfl
  | succ k ih =>
    rw [routed, PMF.mem_support_map_iff] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [tagged, PMF.mem_support_bind_iff] at hz
    obtain ⟨d, _, hz⟩ := hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    simp only [attach, List.length_append, List.length_singleton, ih y hy]

/-- Each valid route is an atom of mass (2m)⁻ᴶ times the mark mass.
This states the rate per leaf with the value and the route in one law. -/
theorem routed_apply (p : PMF α) (k : ℕ) (x : Record m α) (hk : x.inner.length = k) :
    routed m p k x = ((Fintype.card (Digit m) : ℝ≥0∞)⁻¹) ^ (k + 1) * p x.value := by
  induction k generalizing x with
  | zero =>
    obtain ⟨r, ds, a⟩ := x
    change ds.length = 0 at hk
    obtain rfl := List.length_eq_zero_iff.mp hk
    have inj : Function.Injective (baseRecord : Digit m × α → Record m α) :=
      fun u v h => congrArg (fun t : Record m α => (t.rootDigit, t.value)) h
    exact (map_inj _ _ inj (r, a)).trans (by rw [tagged_apply, pow_one])
  | succ k ih =>
    obtain ⟨r, ds, a⟩ := x
    change ds.length = k + 1 at hk
    cases e : ds.reverse with
    | nil => simp [List.reverse_eq_nil_iff.mp e] at hk
    | cons d ys =>
      have he := congrArg List.reverse e
      rw [List.reverse_reverse, List.reverse_cons] at he
      subst ds
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hk
      let y : Record m α := ⟨d, ys.reverse, a⟩
      rw [routed]
      change ((tagged (Digit m) (routed m p k)).map attach) (attach (r, y)) = _
      rw [map_inj _ _ attach_injective, tagged_apply, ih y hk, pow_succ' _ (k + 1), mul_assoc]

/-- A prefix of independent routed marks, with one Poisson rate r per leaf. -/
def routedStream (m : ℕ) [NeZero m] (r : ℝ≥0) (p : PMF α) (k : ℕ) :=
  stream ((Fintype.card (Digit m) : ℝ≥0) ^ (k + 1) * r) (routed m p k)

theorem routedStream_depth (r : ℝ≥0) (p : PMF α) (k : ℕ) (xs : List (Record m α))
    (h : xs ∈ (routedStream m r p k).support) :
    ∀ x ∈ xs, x.inner.length = k := by
  rw [routedStream, stream, PMF.mem_support_bind_iff] at h
  obtain ⟨n, _, hn⟩ := h
  exact iid_forall _ _ (routed_depth p k) n xs hn

theorem routedStream_length (r : ℝ≥0) (p : PMF α) (k : ℕ) :
    (routedStream m r p k).map List.length = count (((2 * m) ^ (k + 1) : ℕ) * r) := by
  rw [routedStream, length_law]
  simp only [Digit, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
    Nat.mul_comm m 2]

private theorem routedStream_zero (r : ℝ≥0) (p : PMF α) :
    routedStream m r p 0 =
      (stream (↑(Fintype.card (Digit m)) * r) (tagged (Digit m) p)).map (List.map baseRecord) := by
  rw [routedStream, routed, pow_one, stream_map]

private theorem routedStream_succ (r : ℝ≥0) (p : PMF α) (k : ℕ) :
    routedStream m r p (k + 1) =
      (stream (↑(Fintype.card (Digit m)) * ((Fintype.card (Digit m) : ℝ≥0) ^ (k + 1) * r))
        (tagged (Digit m) (routed m p k))).map (List.map attach) := by
  rw [routedStream, routed, stream_map, pow_succ' _ (k + 1), mul_assoc]

/-- All 2m ordered leaf streams of a depth-one tree are independent. -/
theorem leaf_product (r : ℝ≥0) (p : PMF α) (xs : Digit m → List α) :
    ((routedStream m r p 0).map leafLists) xs = ∏ i, stream r p (xs i) := by
  rw [routedStream_zero, PMF.map_comp]
  simpa only [Function.comp_def, leafLists_base] using split_uniform r p xs

/-- The 2m child streams are independent *as ordered lists of records*,
including every remaining routing digit. Each uses the same per-leaf rate. -/
theorem child_product (r : ℝ≥0) (p : PMF α) (k : ℕ)
    (xs : Digit m → List (Record m α)) :
    ((routedStream m r p (k + 1)).map children) xs = ∏ i, routedStream m r p k (xs i) := by
  rw [routedStream_succ, PMF.map_comp]
  simp only [Function.comp_def, children_attach]
  exact split_uniform _ _ xs

theorem leaf_pair (r : ℝ≥0) (p : PMF α) {i j : Digit m} (hij : i ≠ j)
    (f : List α → List α → ℝ≥0∞) :
    avg (routedStream m r p 0) (fun xs => f (leafLists xs i) (leafLists xs j)) =
      tensor (stream r p) (stream r p) f :=
  (avg_map _ leafLists (fun xs => f (xs i) (xs j))).symm.trans
    (pair_marginal (stream r p) _ (leaf_product r p) hij f)

theorem child_pair (r : ℝ≥0) (p : PMF α) (k : ℕ) {i j : Digit m} (hij : i ≠ j)
    (f : List (Record m α) → List (Record m α) → ℝ≥0∞) :
    avg (routedStream m r p (k + 1)) (fun xs => f (children xs i) (children xs j)) =
      tensor (routedStream m r p k) (routedStream m r p k) f :=
  (avg_map _ children (fun xs => f (xs i) (xs j))).symm.trans
    (pair_marginal (routedStream m r p k) _ (child_product r p k) hij f)

/-- Process all subtrees independently by arbitrary deterministic functions.
For child probabilities the complete chronology inside each subtree is available. -/
theorem child_processed (r : ℝ≥0) (p : PMF α) (k : ℕ)
    (F : Digit m → List (Record m α) → β) (ys : Digit m → β) :
    ((routedStream m r p (k + 1)).map (fun xs i => F i (children xs i))) ys =
      ∏ i, (routedStream m r p k).map (F i) (ys i) := by
  simpa only [PMF.map_comp, Function.comp_def] using
    product_map (routedStream m r p k) _ (child_product r p k) F ys

/-- Any two disjoint collections of children can be combined separately.
For instance each side can inspect both children belonging to a whole group. -/
theorem child_blocks (r : ℝ≥0) (p : PMF α) (k : ℕ)
    {s t : Finset (Digit m)} (disj : Disjoint s t)
    (F : (Digit m → List (Record m α)) → β) (G : (Digit m → List (Record m α)) → γ)
    (hF : ∀ x y, (∀ i ∈ s, x i = y i) → F x = F y)
    (hG : ∀ x y, (∀ i ∈ t, x i = y i) → G x = G y)
    (f : β → γ → ℝ≥0∞) :
    let law := routedStream m r p (k + 1)
    avg law (fun xs => f (F (children xs)) (G (children xs))) =
      tensor (law.map (F ∘ children)) (law.map (G ∘ children)) f := by
  simpa only [avg_map, PMF.map_comp] using
    block_marginal (routedStream m r p k) _ (child_product r p k) disj F G hF hG f

/-- The fixed-depth deterministic layer identity holds everywhere in
the support of the Poissonized input, with no additional exceptional event. -/
theorem stream_layers {κ : Type*} [DecidableEq κ] (R : Rules α κ)
    (r : ℝ≥0) (p : PMF α) (k : ℕ) (xs : List (Record m α))
    (h : xs ∈ (routedStream m r p k).support) :
    (run (push R id) initial xs).2 =
      (run (keyed (root id)) (fun _ => empty) ((layers R k xs).map (direct R))).2 :=
  online_eq_layers R k xs (routedStream_depth r p k xs h)

end CVP.Poisson
