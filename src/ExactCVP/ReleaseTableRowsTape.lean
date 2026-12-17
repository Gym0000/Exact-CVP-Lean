import ExactCVP.ReleaseTableRowsSelect

/-!
# A projected table on one finite uniform string

There is a separate stopped tree for each repetition. At zero shear rank
the matrix part of the string has length zero. Each record still has its own
payload, group numbers and side bits at all levels, including the root.
-/

namespace CVPRelease.TableRows

open CVP CVP.BinaryFiber CVP.IntegerAveraging GDD.Prob
open Front (Bits)

variable {p m B N : ℕ}

/-- In the projection case every index is on the right. -/
abbrev Order (m : ℕ) := Fin m ≃ Fin (15 * 0) ⊕ Fin m

/-- Canonical order when no permutation of the columns is requested. -/
def standardOrder (m : ℕ) : Order m where
  toFun := Sum.inr
  invFun := Sum.elim Fin.elim0 id
  left_inv _ := rfl
  right_inv x := by
    cases x with
    | inl i => exact Fin.elim0 i
    | inr _ => rfl

/-- Exact length of the entire tape, with zero bits for the empty shear. -/
abbrev tapeBits (m j w B R : ℕ) : ℕ := Front.totalBits 0 m m j w B R

abbrev Tape (m j w B R : ℕ) := Bits (tapeBits m j w B R)

theorem tapeBits_eq (m j w B R : ℕ) :
    tapeBits m j w B R =
      R * (2 ^ (m + 4*w) * (B + (j+1) * (2*(j+1)+1))) := by
  simp only [tapeBits, Front.totalBits_eq, Nat.mul_zero, Nat.zero_mul,
    Nat.zero_add, Nat.sub_zero]

theorem caps (m w : ℕ) :
    Front.arrivals m 0 w = 2 ^ (m + 4*w) ∧ Front.cap m 0 w = 2 ^ (m + 4*w) :=
  ⟨rfl, rfl⟩

/-- Ordered observations, with every occurrence intact, from the actual front end. -/
def raw (order : Order m) (j w R : ℕ) (sample : Bits B → Vec m)
    (x : Tape m j w B R) : List (Vec m) :=
  Front.execute (fun z i => z (order.invFun i)) order.toFun j m w R (fun _ => sample) x

/-- Build one complete projected table. The matrix may be rectangular.
There are no analytic inputs, rank checks or tests of successful coverage. -/
def rows (A : Matrix (Fin p) (Fin m) ℚ) (t : Fin p → ℚ) (qSq : ℚ) (n₀ : ℕ)
    (order : Order m) (j w R : ℕ) (sample : Bits B → Vec m) (x : Tape m j w B R) :
    List (Vec m) :=
  select (score A t) (margin n₀ qSq) (raw order j w R sample x)

/-- The standard column order needs no equivalence supplied by the caller. -/
def build (A : Matrix (Fin p) (Fin m) ℚ) (t : Fin p → ℚ) (qSq : ℚ) (n₀ j w R : ℕ)
    (sample : Bits B → Vec m) : Tape m j w B R → List (Vec m) :=
  rows A t qSq n₀ (standardOrder m) j w R sample

/-- The same program at the specified integer confidence budget. -/
def buildAt (A : Matrix (Fin p) (Fin m) ℚ) (t : Fin p → ℚ) (qSq : ℚ) (n₀ j w k : ℕ)
    (sample : Bits B → Vec m) :
    Tape m j w B (Cover.repetitions m w k) → List (Vec m) :=
  build A t qSq n₀ j w (Cover.repetitions m w k) sample

section Deterministic

variable (A : Matrix (Fin p) (Fin m) ℚ) (t : Fin p → ℚ) (qSq : ℚ) (n₀ : ℕ)
    (order : Order m) (j w R : ℕ) (sample : Bits B → Vec m) (x : Tape m j w B R)

theorem raw_length : (raw order j w R sample x).length ≤ R * 2 ^ (m + 4*w) :=
  Front.execute_length _ _ _ _ _ _ _ _

theorem rows_sublist :
    (rows A t qSq n₀ order j w R sample x).Sublist (raw order j w R sample x) :=
  select_sublist ..

theorem rows_nodup : (rows A t qSq n₀ order j w R sample x).Nodup :=
  select_nodup ..

theorem rows_length : (rows A t qSq n₀ order j w R sample x).length ≤ R * 2 ^ (m + 4*w) :=
  (rows_sublist A t qSq n₀ order j w R sample x).length_le.trans
    (raw_length order j w R sample x)

/-- Characterization at the observed minimum of all capped emissions on the tape. -/
theorem mem_rows (z : Vec m) :
    z ∈ rows A t qSq n₀ order j w R sample x ↔
      z ∈ raw order j w R sample x ∧
        ∃ a, minimum (score A t) (raw order j w R sample x) = some a ∧
          score A t z ≤ a + (n₀ : ℚ)^3 * qSq := by
  rw [rows, mem_select, margin_eq]

theorem rows_keeps_ties {y z : Vec m} (hy : y ∈ rows A t qSq n₀ order j w R sample x)
    (hz : z ∈ raw order j w R sample x) (he : score A t z = score A t y) :
    z ∈ rows A t qSq n₀ order j w R sample x :=
  select_keeps_ties _ _ _ hy hz he

theorem rows_eq_nil_iff (hq : 0 ≤ qSq) :
    rows A t qSq n₀ order j w R sample x = [] ↔ raw order j w R sample x = [] :=
  select_eq_nil_iff _ _ _ (by rw [margin_eq]; positivity)

@[simp] theorem rows_zero (x₀ : Tape m j w B 0) :
    rows A t qSq n₀ order j w 0 sample x₀ = [] := rfl

end Deterministic

/-- For the distribution proof, keep the exact records read by the program,
dropping only the unique empty matrix from each trial. -/
def batches (j w R : ℕ) (sample : Bits B → Vec m) (x : Tape m j w B R) :
    List (Cover.Batch (Front.groups j) m) :=
  (Front.readHistory (d := 0) (m := m) j w R (fun _ => sample) x).map Prod.snd

theorem maps_unique (M M' : Maps (15 * 0) m) : M = M' := by
  funext i
  exact Fin.elim0 i

theorem trial_snd (N : ℕ) [NeZero N] (j w : ℕ) (sample : Bits B → Vec m) :
    (Front.trial (d := 0) (m := m) N j w (fun _ => sample)).map Prod.snd =
      Cover.batchLaw N j w sample := by
  rw [Front.trial, PMF.map_bind]
  simp only [PMF.map_comp, show ∀ M : Maps (15*0) m,
    (Prod.snd ∘ (Prod.mk M : Cover.Batch N m → _)) = id from fun _ => rfl,
    PMF.map_id, PMF.bind_const]
  rfl

/-- Exact joint law of the routed history, before running any stopping loop. -/
theorem batches_law (j w R : ℕ) (sample : Bits B → Vec m) :
    (Poisson.uniform (Tape m j w B R)).map (batches j w R sample) =
      iidList (Cover.batchLaw (Front.groups j) j w sample) R := by
  change (Poisson.uniform _).map (List.map Prod.snd ∘
    Front.readHistory (d := 0) (m := m) j w R (fun _ => sample)) = _
  rw [← PMF.map_comp, Front.map_readHistory, ← Routed.same_iid, ← Poisson.iid_map,
    trial_snd, Routed.same_iid]

theorem uniform_mem {a : ℕ} (x : Bits a) : x ∈ (Poisson.uniform (Bits a)).support := by
  rw [Poisson.uniform, PMF.mem_support_ofFintype_iff]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

theorem batches_support (j w R : ℕ) (sample : Bits B → Vec m) (x : Tape m j w B R) :
    batches j w R sample x ∈ (iidList (Cover.batchLaw (Front.groups j) j w sample) R).support := by
  rw [← batches_law, PMF.mem_support_map_iff]
  exact ⟨x, uniform_mem x, rfl⟩

/-- These are counts of the inputs read, independently of early stopping. -/
theorem batches_shape (j w R : ℕ) (sample : Bits B → Vec m) (x : Tape m j w B R) :
    (batches j w R sample x).length = R ∧
      ∀ xs ∈ batches j w R sample x, xs.length = 2 ^ (m + 4*w) ∧
        ∀ r ∈ xs, r.inner.length = j :=
  Cover.history_shape sample j w R (batches_support j w R sample x)

section Interpretation

variable {E : Type*} [NormedAddCommGroup E] {K : AddSubgroup E}
    (e : K ≃+ ((Fin (15 * 0) ⊕ Fin m) → ℤ)) (M : Maps (15 * 0) m)
    (b : K ≃+ Vec m) (order : Order m)

theorem one_eq (w : ℕ) (r : Front.Run 0 m N m) :
    Front.one e b order m w r = Cover.output e M b order w r.2 := by
  rw [Front.one_eq_capped, Cover.output, maps_unique r.1 M]
  rfl

/-- On each tape, the separate trees use exactly the two caps of Cover.output.
The matrix in the statement is arbitrary since its row type is empty. -/
theorem execute_eq (j w R : ℕ) (sample : Bits B → Vec m) (x : Tape m j w B R) :
    Front.execute (fun z => e (b.symm z)) order.toFun j m w R (fun _ => sample) x =
      Cover.collect (Cover.output e M b order w) (batches j w R sample x) := by
  change (Front.readHistory (d := 0) (m := m) j w R (fun _ => sample) x).flatMap
    (Front.one e b order m w) = _
  rw [Cover.collect, batches, List.flatMap_map]
  exact congrArg (fun f => List.flatMap f _) (funext (one_eq e M b order w))

/-- Interpret the entire ordered multiset of observations, before scoring. -/
theorem raw_map (hsplit : (fun z => e (b.symm z)) = fun z i => z (order.invFun i))
    (j w R : ℕ) (sample : Bits B → Vec m) (x : Tape m j w B R) :
    (raw order j w R sample x).map b.symm =
      Cover.collect (Cover.one e M b order w) (batches j w R sample x) := by
  unfold raw
  rw [← hsplit, execute_eq e M b order, Cover.collect, List.map_flatMap]
  rfl

end Interpretation

#print axioms Order
#print axioms standardOrder
#print axioms tapeBits
#print axioms Tape
#print axioms raw
#print axioms rows
#print axioms build
#print axioms buildAt
#print axioms batches
#print axioms tapeBits_eq
#print axioms caps
#print axioms raw_length
#print axioms rows_sublist
#print axioms rows_nodup
#print axioms rows_length
#print axioms mem_rows
#print axioms rows_keeps_ties
#print axioms rows_eq_nil_iff
#print axioms rows_zero
#print axioms maps_unique
#print axioms trial_snd
#print axioms batches_law
#print axioms uniform_mem
#print axioms batches_support
#print axioms batches_shape
#print axioms one_eq
#print axioms execute_eq
#print axioms raw_map

end CVPRelease.TableRows
