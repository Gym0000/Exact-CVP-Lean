import ExactCVP.ReleaseForestCostReader

/-!
# Actual adaptive inputs and the outgoing rank

The successor proof only needs squared lengths and the rational variance.
The reduction assumption is reserved for the separate first-cut saving.
-/

namespace CVPRelease.ForestCost

open CVP CVP.Parameters CVP.IntegerAveraging RationalChart

/-- Arguments that change across a recursive edge. -/
structure Call (p : ℕ) where
  rank : ℕ
  basis : Spec.Basis p rank
  target : Fin p → ℚ
  variance : ℚ

namespace Call

variable {p n b f : ℕ} (C : Call p)

def step (n : ℕ) := Projector.step C.basis C.variance n
def cut (n : ℕ) := (C.step n).cut.val
def out (n : ℕ) := C.rank - C.cut n
def inner (n : ℕ) := 24 * Regime.logarithm n * (C.step n).index - 1
def scale (n : ℕ) := Pick.qSq C.variance n (C.step n).index

theorem cut_le (n : ℕ) : C.cut n ≤ C.rank := Nat.le_of_lt_succ (C.step n).cut.isLt
theorem out_le (n : ℕ) : C.out n ≤ C.rank := Nat.sub_le ..

/-- Computed width for the auxiliary zero-shear sampler. -/
def width (n : ℕ) := widthBits C.basis (C.cut_le n) (C.scale n)

/-- The next call whenever the variance field is present. -/
def child (n : ℕ) (u : ℚ) : Call p :=
  ⟨C.out n, Projector.image C.basis (C.cut n), projectOff C.basis (C.cut n) C.target, u⟩

abbrev Output (n : ℕ) := List (Vec (C.out n))

def reader (n : ℕ) (xs : C.Output n) :=
  AuxReader.erase p C.rank C.basis (C.cut n) (C.cut_le n) C.target C.variance n
    (C.step n).index (C.inner n + 1) xs

def ticketWidth (n : ℕ) (xs : C.Output n) :=
  ticket C.basis (C.cut n) C.target (C.scale n) n xs

def reps (n b : ℕ) := Cover.repetitions C.rank (Regime.pad n) b

/-- The argument passed to SupplyBits in RecPlan.emit. -/
def request (n b : ℕ) (xs : C.Output n) :=
  TableRows.tapeBits C.rank (C.inner n) (Regime.pad n) (C.reader n xs).bits (C.reps n b)

def result (n b : ℕ) (q : ℚ) (xs : C.Output n) (x : Front.Bits (C.request n b xs)) :=
  TableRows.buildAt C.basis C.target q n (C.inner n) (Regime.pad n) b (C.reader n xs).sample x

def raw (n b : ℕ) (xs : C.Output n) (x : Front.Bits (C.request n b xs)) :=
  TableRows.raw (TableRows.standardOrder C.rank) (C.inner n) (Regime.pad n) (C.reps n b)
    (C.reader n xs).sample x

theorem emit_eq {M : Type → Type} [Monad M] (supply : RecPlan.SupplyBits M)
    (n b : ℕ) (q : ℚ) (xs : C.Output n) :
    RecPlan.emit supply C.basis C.target C.variance q n b xs =
      C.result n b q xs <$> supply (C.request n b xs) := rfl

theorem result_spec (n b : ℕ) (q : ℚ) (xs : C.Output n) (x : Front.Bits (C.request n b xs)) :
    (C.result n b q xs x).Nodup ∧ (C.result n b q xs x).Sublist (C.raw n b xs x) ∧
    (C.raw n b xs x).length ≤ rows n b C.rank :=
  ⟨TableRows.rows_nodup .., TableRows.rows_sublist .., TableRows.raw_length ..⟩

theorem reader_eq (n : ℕ) (xs : C.Output n) :
    (C.reader n xs).bits =
      mark n (C.cut n) xs.length (C.ticketWidth n xs) (C.width n) :=
  erase_exact p C.rank _ _ _ _ _ _ _ _ _

theorem request_eq (n b : ℕ) (xs : C.Output n) :
    C.request n b xs = rows n b C.rank * ((C.reader n xs).bits + route (C.inner n + 1)) := by
  unfold request
  rw [TableRows.tapeBits_eq, ← Nat.mul_assoc]
  rfl

theorem stopped (n : ℕ) : (C.step n).variance = none ↔ C.out n = 0 := by
  rw [step, Projector.step_none_iff]
  change C.cut n = C.rank ↔ C.rank - C.cut n = 0
  have := C.cut_le n
  omega

theorem depth (hn : 0 < n) : C.inner n + 1 ≤ maxDepth n := by
  have sel := Pick.choose_min (Projector.squares C.basis) C.variance hn
  exact (RecPlan.order n hn sel.1).trans_le (Pick.depth_le_maxDepth sel.2.1)

/-- A present variance implies positive outgoing rank. Even for a zero
first cut, the successor removes at least one column. -/
theorem progress {u : ℚ} (hm : C.rank ≤ n) (hv : 0 < C.variance)
    (move : (C.step n).variance = some u) :
    0 < C.out n ∧ 0 < u ∧ 0 < (C.child n u).cut n ∧ (C.child n u).out n < C.out n := by
  have ho : 0 < C.out n := Nat.pos_of_ne_zero fun h =>
    Option.some_ne_none u (move.symm.trans ((C.stopped n).mpr h))
  have ht : C.cut n < C.rank := Nat.sub_pos_iff_lt.mp ho
  have hp := Real.sqrt_pos.mpr (Rat.cast_pos.mpr hv : (0:ℝ) < C.variance)
  obtain ⟨he, spec⟩ := Pick.successor_spec (Projector.squares C.basis) C.variance
    (columnMap C.basis) hm hp (Projector.cast_squares C.basis)
    (Real.sq_sqrt (Rat.cast_nonneg.mpr hv.le)).symm (C.step n).index ⟨C.cut n, ht⟩
  have eq := Option.some.inj (move.symm.trans he)
  have removes : 0 < (C.child n u).cut n := by
    change 0 < (Projector.step (Projector.image C.basis (C.cut n)) u n).cut.val
    rw [Projector.step_image, eq]
    exact spec.removes
  subst u
  exact ⟨ho, spec.positive, removes, Nat.sub_lt ho removes⟩

/-- Largest blank-key width along the actual recursion, skipping the
initial call which never emits its own table. No random data enter. -/
def peak (n : ℕ) : ℕ → Call p → ℕ
  | 0, _ => 0
  | f+1, D =>
    match (D.step n).variance with
    | none => 0
    | some u => max ((D.child n u).width n) (peak n f (D.child n u))

theorem peak_step {u : ℚ} (move : (C.step n).variance = some u) :
    peak n (f+1) C = max ((C.child n u).width n) (peak n f (C.child n u)) := by
  rw [peak, move]

end Call

#print axioms Call.step
#print axioms Call.cut_le
#print axioms Call.width
#print axioms Call.child
#print axioms Call.reader
#print axioms Call.ticketWidth
#print axioms Call.request
#print axioms Call.result
#print axioms Call.raw
#print axioms Call.peak
#print axioms Call.emit_eq
#print axioms Call.reader_eq
#print axioms Call.request_eq
#print axioms Call.progress
#print axioms Call
#print axioms Call.Output
#print axioms Call.out_le
#print axioms Call.result_spec
#print axioms Call.stopped
#print axioms Call.depth
#print axioms Call.peak_step

end CVPRelease.ForestCost
