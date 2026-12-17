import ExactCVP.ReleaseRadix

/-! The meaning of a descriptor is specified on offsets of the actual ID stream.
The prefix relation below also applies while a run is still growing. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Groups

structure Desc where
  key : ℕ
  start : ℕ
  len : ℕ

def Desc.contains (d : Desc) (j : ℕ) : Prop :=
  d.start ≤ j ∧ j < d.start + d.len

variable {u k a c : ℕ} {f : Fin u → ℕ} {ys xs : List (Fin u)} {ds : List Desc} {d : Desc}

/-- IDs remain in the original array. A descriptor is a view of a contiguous slice. -/
def Desc.rows (d : Desc) (ys : List (Fin u)) : List (Fin u) :=
  (ys.drop d.start).take d.len

/-- A table covering exactly the first `k` offsets of `ys`. -/
structure Partition (f : Fin u → ℕ) (ys : List (Fin u)) (k : ℕ) (ds : List Desc) : Prop where
  bound : k ≤ ys.length
  count : ds.length ≤ k
  ordered : ds.Pairwise (fun x y => x.key < y.key)
  valid : ∀ d ∈ ds, 0 < d.len ∧ d.start + d.len ≤ k
  uniform : ∀ d ∈ ds, ∀ j (hj : j < ys.length), d.contains j → f ys[j] = d.key
  cover : ∀ j < k, ∃ d ∈ ds, d.contains j
  total : (ds.map Desc.len).sum = k
  concat : ds.flatMap (fun d => d.rows ys) = ys.take k

theorem Partition.empty (f : Fin u → ℕ) (ys : List (Fin u)) : Partition f ys 0 [] :=
  ⟨Nat.zero_le _, le_rfl, .nil, by simp, by simp, by simp, rfl, by simp⟩

theorem Partition.push (part : Partition f ys a ds) (pos : a < k) (size : k ≤ ys.length)
    (lower : ∀ d ∈ ds, d.key < c)
    (same : ∀ j (hj : j < ys.length), a ≤ j → j < k → f ys[j] = c) :
    Partition f ys k (ds ++ [⟨c, a, k-a⟩]) := by
  have n := part.count
  refine ⟨size, by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.pairwise_append]
    exact ⟨part.ordered, by simp, by simpa using lower⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨p,b⟩ := part.valid e h
      exact ⟨p, by omega⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨by dsimp; omega, by dsimp; omega⟩
  · intro e he j hj h
    rcases List.mem_append.mp he with old | last
    · exact part.uniform e old j hj h
    · obtain rfl := List.mem_singleton.mp last
      simp only [Desc.contains] at h
      exact same j hj h.1 (by omega)
  · intro j hj
    by_cases prev : j < a
    · obtain ⟨e,he,h⟩ := part.cover j prev
      exact ⟨e, List.mem_append_left _ he, h⟩
    · exact ⟨⟨c,a,k-a⟩, by simp, by simp only [Desc.contains]; omega⟩
  · simp [part.total, Nat.add_sub_of_le pos.le]
  · rw [List.flatMap_append, part.concat]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Desc.rows]
    rw [← List.take_add, Nat.add_sub_of_le pos.le]

theorem Partition.key_injective (h : Partition f ys k ds) {e : Desc}
    (hd : d ∈ ds) (he : e ∈ ds) (eq : d.key = e.key) : d = e := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hd
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact False.elim ((ne_of_lt (h.ordered.rel_get_of_lt lt)) eq)
  · rfl
  · exact False.elim ((ne_of_lt (h.ordered.rel_get_of_lt gt)) eq.symm)

/-- Every offset has a unique owner, even if several offsets have the same ID. -/
theorem Partition.once (h : Partition f ys k ds) (j : ℕ) (hj : j < k) :
    ∃! d, d ∈ ds ∧ d.contains j := by
  obtain ⟨e, he, here⟩ := h.cover j hj
  have lt := hj.trans_le h.bound
  refine ⟨e, ⟨he, here⟩, ?_⟩
  rintro d ⟨hd, hit⟩
  exact h.key_injective hd he
    ((h.uniform d hd j lt hit).symm.trans (h.uniform e he j lt here))

/-- Uniqueness is also at the level of physical descriptor slots. -/
theorem Partition.slot (h : Partition f ys k ds) (j : ℕ) (hj : j < k) :
    ∃! i : Fin ds.length, (ds.get i).contains j := by
  obtain ⟨d, ⟨hd, hit⟩, only⟩ := h.once j hj
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hd
  refine ⟨i, hit, ?_⟩
  intro l hl
  have eq := only _ ⟨List.get_mem ds l, hl⟩
  rcases lt_trichotomy l i with lt | rfl | gt
  · exact False.elim ((ne_of_lt (h.ordered.rel_get_of_lt lt)) (congrArg Desc.key eq))
  · rfl
  · exact False.elim ((ne_of_lt (h.ordered.rel_get_of_lt gt)) (congrArg Desc.key eq.symm))

theorem Partition.reassemble (h : Partition f ys ys.length ds) :
    ds.flatMap (fun d => d.rows ys) = ys := by
  rw [h.concat, List.take_length]

/-- Both directions are needed for maximality, including the endpoints. -/
theorem Partition.exact_key (h : Partition f ys ys.length ds) (hd : d ∈ ds)
    (j : ℕ) (hj : j < ys.length) : d.contains j ↔ f ys[j] = d.key := by
  refine ⟨h.uniform d hd j hj, ?_⟩
  intro eq
  obtain ⟨e, he, hit⟩ := h.cover j hj
  exact h.key_injective he hd ((h.uniform e he j hj hit).symm.trans eq) ▸ hit

theorem Partition.rows_length (h : Partition f ys ys.length ds) (hd : d ∈ ds) :
    (d.rows ys).length = d.len := by
  have := (h.valid d hd).2
  simp only [Desc.rows, List.length_take, List.length_drop]
  omega

theorem Partition.rows_filter (h : Partition f ys ys.length ds) (hd : d ∈ ds) :
    d.rows ys = ys.filter (fun i => f i == d.key) := by
  let p := fun i => f i == d.key
  have before : (ys.take d.start).filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi
    simp only [List.length_take] at hj
    rw [List.getElem_take]
    simp only [p, beq_iff_eq, ← h.exact_key hd j _, Desc.contains]
    omega
  have after : (ys.drop (d.start+d.len)).filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi
    rw [List.getElem_drop]
    simp only [p, beq_iff_eq, ← h.exact_key hd _ _, Desc.contains]
    omega
  have middle : (d.rows ys).filter p = d.rows ys := by
    apply List.filter_eq_self.mpr
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi
    rw [h.rows_length hd] at hj
    simp only [Desc.rows, List.getElem_take, List.getElem_drop, p, beq_iff_eq,
      ← h.exact_key hd _ _, Desc.contains]
    omega
  have split : ys.take d.start ++ (d.rows ys ++ ys.drop (d.start+d.len)) = ys := by
    rw [Desc.rows, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  exact (show d.rows ys = (ys.take d.start ++ (d.rows ys ++ ys.drop (d.start+d.len))).filter p
    by rw [List.filter_append, List.filter_append, before, after, middle]; simp).trans
      (congrArg (List.filter p) split)

/-- Specification relative to the unsorted input. The stable slice equality is
list equality, including multiplicities and order within each key. -/
structure Grouped (f : Fin u → ℕ) (xs ys : List (Fin u)) (ds : List Desc) : Prop where
  partition : Partition f ys ys.length ds
  stable : ∀ d ∈ ds, d.rows ys = xs.filter (fun i => f i == d.key)

theorem Partition.grouped (h : Partition f ys ys.length ds)
    (stable : ∀ c, ys.filter (fun i => f i == c) = xs.filter (fun i => f i == c)) :
    Grouped f xs ys ds :=
  ⟨h, fun _ hd => (h.rows_filter hd).trans (stable _)⟩

end CVPRelease.Groups
