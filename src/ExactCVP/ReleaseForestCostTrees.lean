import ExactCVP.ReleaseForestCostCaps

/-!
# Counts on the actual finite batches

The tape supplies every record of every repetition. An early stop may
leave records unread by the pairing loop. Each tree measurement keeps
these two counts separate and uses the clipped burst at the last step.
-/

namespace CVPRelease.ForestCost

open CVP CVP.IntegerAveraging CVP.PairStream

variable {N m B j w R : ℕ} {α : Type*}

/-- A sum of observations counts repeated equal occurrences separately. -/
def total (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => f x + total f xs

theorem total_eq (f : α → ℕ) (xs : List α) : total f xs = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total, List.map_cons, List.sum_cons, ih]

theorem total_cons (f : α → ℕ) (x : α) (xs : List α) :
    total f (x :: xs) = f x + total f xs := rfl

theorem total_const {f : α → ℕ} {xs : List α} {c : ℕ}
    (h : ∀ x ∈ xs, f x = c) : total f xs = xs.length * c := by
  induction xs with
  | nil => exact (Nat.zero_mul c).symm
  | cons x xs ih =>
    rw [total_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem total_le {f g : α → ℕ} {xs : List α} (h : ∀ x ∈ xs, f x ≤ g x) :
    total f xs ≤ total g xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem total_bound {f : α → ℕ} {xs : List α} {c : ℕ} (h : ∀ x ∈ xs, f x ≤ c) :
    total f xs ≤ xs.length * c :=
  (total_le (g := fun _ => c) h).trans_eq (total_const fun _ _ => rfl)

theorem total_mul (f : α → ℕ) (c : ℕ) (xs : List α) :
    total (fun x => f x * c) xs = total f xs * c := by
  induction xs with
  | nil => exact (Nat.zero_mul c).symm
  | cons x xs ih => rw [total_cons, total_cons, ih, Nat.add_mul]

theorem total_factor {f g : α → ℕ} {xs : List α} {c : ℕ} (h : ∀ x ∈ xs, f x ≤ g x * c) :
    total f xs ≤ total g xs * c :=
  (total_le (g := fun x => g x * c) h).trans_eq (total_mul g c xs)

/-- Rule at zero shear and in the same order as TableRows.buildAt. -/
def rules (m : ℕ) :=
  let o := TableRows.standardOrder m
  IntegerTree.rules (Front.key (fun z i => z (o.invFun i)) o.toFun (RationalReader.blanks 0 m))

/-- Record count, allocated routing digits, inspected prefix and emitted roots. -/
structure TreeCount where
  records : ℕ
  digits : ℕ
  inspected : ℕ
  roots : ℕ

def measure (w : ℕ) (xs : Cover.Batch N m) : TreeCount :=
  let z := ForestBound.stopped (rules m) (Front.arrivals m 0 w) (Front.cap m 0 w) initial xs
  ⟨xs.length, total (fun a => a.inner.length + 1) xs, z.1.1, z.1.2.length⟩

theorem measure_bounds (w : ℕ) (xs : Cover.Batch N m) :
    (measure w xs).inspected ≤ xs.length ∧ (measure w xs).roots ≤ 2 ^ (m + 4*w) := by
  unfold measure
  rw [ForestBound.stopped_eq]
  have h := limited_bounds (rules m) (Front.arrivals m 0 w) (Front.cap m 0 w) initial xs
  exact ⟨h.1.trans (min_le_right ..), h.2.1⟩

theorem measure_roots (w : ℕ) (r : Front.Run 0 m N m) :
    let o := TableRows.standardOrder m
    (measure w r.2).roots =
      (Front.runTree (fun z i => z (o.invFun i)) o.toFun m w r).length := by
  intro o
  rw [Front.runTree, TableRows.maps_unique r.1 (RationalReader.blanks 0 m),
    ← ForestBound.stopped_loop, List.length_map]
  rfl

/-- One observation per fresh tree state, in tape order. -/
def forest (j w R : ℕ) (sample : Front.Bits B → Vec m)
    (x : TableRows.Tape m j w B R) :=
  (TableRows.batches j w R sample x).map (measure w)

theorem forest_roots (j w R : ℕ) (sample : Front.Bits B → Vec m)
    (x : TableRows.Tape m j w B R) :
    total TreeCount.roots (forest j w R sample x) =
      (TableRows.raw (TableRows.standardOrder m) j w R sample x).length := by
  rw [total_eq, forest, TableRows.batches, TableRows.raw, Front.execute, Front.runForest,
    List.length_flatMap, List.map_map, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun r _ => measure_roots w r)

structure Shape (m j w R : ℕ) (ts : List TreeCount) : Prop where
  trees : ts.length = R
  each : ∀ c ∈ ts, c.records = 2 ^ (m + 4*w) ∧ c.digits = c.records * (j+1) ∧
    c.inspected ≤ c.records ∧ c.roots ≤ c.records

theorem shape (j w R : ℕ) (sample : Front.Bits B → Vec m)
    (x : TableRows.Tape m j w B R) : Shape m j w R (forest j w R sample x) := by
  obtain ⟨hlen, hall⟩ := TableRows.batches_shape j w R sample x
  refine ⟨by rw [forest, List.length_map, hlen], ?_⟩
  intro c hc
  obtain ⟨xs, hx, rfl⟩ := List.mem_map.mp hc
  obtain ⟨size, inner⟩ := hall xs hx
  obtain ⟨seen, emitted⟩ := measure_bounds w xs
  exact ⟨size, total_const fun a ha => congrArg Nat.succ (inner a ha), seen,
    emitted.trans_eq size.symm⟩

variable {ts : List TreeCount}

theorem Shape.records (s : Shape m j w R ts) :
    total TreeCount.records ts = R * 2 ^ (m + 4*w) := by
  rw [total_const (fun c hc => (s.each c hc).1), s.trees]

theorem Shape.digits (s : Shape m j w R ts) :
    total TreeCount.digits ts = total TreeCount.records ts * (j+1) := by
  rw [← total_mul, total_eq, total_eq]
  exact congrArg List.sum (List.map_congr_left fun c hc => (s.each c hc).2.1)

theorem Shape.inspected (s : Shape m j w R ts) :
    total TreeCount.inspected ts ≤ total TreeCount.records ts :=
  total_le fun c hc => (s.each c hc).2.2.1

theorem Shape.roots (s : Shape m j w R ts) :
    total TreeCount.roots ts ≤ total TreeCount.records ts :=
  total_le fun c hc => (s.each c hc).2.2.2

#print axioms total
#print axioms rules
#print axioms measure
#print axioms forest
#print axioms forest_roots
#print axioms shape
#print axioms Shape.digits
#print axioms TreeCount
#print axioms Shape
#print axioms total_eq
#print axioms total_cons
#print axioms total_const
#print axioms total_le
#print axioms total_bound
#print axioms total_mul
#print axioms total_factor
#print axioms measure_bounds
#print axioms measure_roots
#print axioms Shape.records
#print axioms Shape.inspected
#print axioms Shape.roots

end CVPRelease.ForestCost
