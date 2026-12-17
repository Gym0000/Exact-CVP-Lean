import ExactCVP.ReleaseSuffixTable

/-!
# Separating preparation arithmetic from integer searches

The two arithmetic traces per row meter the fraction computation through
Euclidean reduction and the supplied integer coin. Their operation counts
are in the upstream Numeric.Eval model. The bounds do not charge host array
operations, the initial minimum scan, or the checks in checkedRat. The
separate search count below counts cumulative comparisons on a successful
ticket. None of these are machine instruction counts.
-/

namespace CVPRelease.Suffix

open Finset GDD.Alg.Exact.Numeric

variable {N r w : ℕ} {P : Type*}

section Preparation

theorem differenceRun_bound {u m q : ℚ} (hu : Coin.HasWidth u w) (hm : Coin.HasWidth m w)
    (hq : Coin.HasWidth q w) : FitsQ (differenceRun u m q) (3 * w + 20) := by
  rw [differenceRun_eq]
  apply (mul_fits (add_fits (rat_fits hu) (neg_fits (rat_fits hm)))
    (reciprocal_fits (rat_fits hq))).mono
  omega

theorem relativeRun_bound {u m q : ℚ} (hu : Coin.HasWidth u w) (hm : Coin.HasWidth m w)
    (hq : Coin.HasWidth q w) :
    Fits (relativeRun u m q) (6 * (3 * w + 20) + 8) ∧
      Coin.HasWidth (relative u m q) (3 * w + 20) := by
  obtain ⟨hf, hnum, hden⟩ := canonical_bound (differenceRun_bound hu hm hq)
  rw [relativeRun, Coin.Trace.reducePair_eq, relative_eq, ← differenceRun_val, ← canonical_eq]
  exact ⟨hf, hnum, hden⟩

theorem coinRun_bound (b : ℕ) {x : ℚ} (hx : Coin.HasWidth x w) :
    Fits (coinRun b x) (Coin.polynomial (w + b)) := by
  rw [← Coin.price_eq_polynomial, coinRun]
  split
  · apply (Coin.roundedRun_bound hx b).mono
    unfold Coin.price Coin.cutoffPrice
    omega
  · apply (Coin.cutoffRun_bound hx b).mono
    unfold Coin.price
    omega

/-- Two concrete evaluations, retaining the exact unreduced arithmetic costs. -/
abbrev RowTrace := Eval (ℤ × ℕ) × Eval ℕ

def rowTrace (b : ℕ) (u m q : ℚ) : RowTrace :=
  let e := relativeRun u m q
  (e, coinRun b (checkedRat e.out.1 e.out.2))

theorem rowTrace_out (b : ℕ) (u m q : ℚ) : (rowTrace b u m q).2.out = numerator b u m q :=
  rfl

/-- One pair per row in the same order as the stored integer array. -/
def buildTrace (v : Fin N → ℚ) (hN : 0 < N) (q : ℚ) (b : ℕ) : List RowTrace :=
  let m := minimum v hN
  List.ofFn fun i => rowTrace b (v i) m q

theorem buildTrace_spec (v : Fin N → ℚ) (hN : 0 < N) (q : ℚ) (b : ℕ) :
    (buildTrace v hN q b).length = N ∧
      (buildTrace v hN q b).map (fun e => e.2.out) = (build v hN q b).toArray.toList := by
  refine ⟨List.length_ofFn, ?_⟩
  rw [buildTrace, List.map_ofFn]
  exact (collect_eq (fun i => numerator b (v i) (minimum v hN) q)).symm

def traceOps : List RowTrace → ℕ
  | [] => 0
  | e :: rest => (e.1.ops + e.2.ops) + traceOps rest

theorem traceOps_eq (l : List RowTrace) :
    traceOps l = (l.map fun e => e.1.ops + e.2.ops).sum := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [traceOps, ih, List.map_cons, List.sum_cons]

/-- The observer includes only operations in the two arithmetic traces. -/
def buildOps (v : Fin N → ℚ) (hN : 0 < N) (q : ℚ) (b : ℕ) : ℕ :=
  traceOps (buildTrace v hN q b)

theorem buildTrace_bound (v : Fin N → ℚ) (hN : 0 < N) (q : ℚ) (b : ℕ)
    (hv : ∀ i, Coin.HasWidth (v i) w) (hq : Coin.HasWidth q w) :
    ∀ e ∈ buildTrace v hN q b,
      Fits e.1 (6 * (3 * w + 20) + 8) ∧ Fits e.2 (Coin.polynomial (3 * w + 20 + b)) := by
  obtain ⟨j, hj⟩ := (minimum_spec v hN).2
  have hm : Coin.HasWidth (minimum v hN) w := hj.symm ▸ hv j
  intro e he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
  obtain ⟨hfit, hwidth⟩ := relativeRun_bound (hv i) hm hq
  exact ⟨hfit, coinRun_bound b hwidth⟩

theorem buildOps_bound (v : Fin N → ℚ) (hN : 0 < N) (q : ℚ) (b : ℕ)
    (hv : ∀ i, Coin.HasWidth (v i) w) (hq : Coin.HasWidth q w) :
    buildOps v hN q b ≤
      N * (6 * (3 * w + 20) + 8 + Coin.polynomial (3 * w + 20 + b)) := by
  rw [buildOps, traceOps_eq]
  refine (List.sum_le_length_nsmul _ (6 * (3 * w + 20) + 8 +
    Coin.polynomial (3 * w + 20 + b)) ?_).trans_eq ?_
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hr, hc⟩ := buildTrace_bound v hN q b hv hq e he
    exact Nat.add_le_add hr.2.2 hc.2.2
  · rw [List.length_map, (buildTrace_spec v hN q b).1, smul_eq_mul]

/-- An input-only choice of the common width for the preceding bound. -/
def inputWidth : {n : ℕ} → (Fin n → ℚ) → ℚ → ℕ
  | 0, _, q => Coin.inputWidth q
  | _ + 1, v, q => max (Coin.inputWidth (v Weights.Pure.first))
      (inputWidth (fun i => v i.succ) q)

theorem inputWidth_bounds (v : Fin N → ℚ) (q : ℚ) :
    (∀ i, Coin.inputWidth (v i) ≤ inputWidth v q) ∧ Coin.inputWidth q ≤ inputWidth v q := by
  induction N with
  | zero => exact ⟨fun i => Fin.elim0 i, le_rfl⟩
  | succ n ih =>
    obtain ⟨hv, hq⟩ := ih (fun i => v i.succ)
    rw [inputWidth]
    refine ⟨fun i => ?_, hq.trans (le_max_right _ _)⟩
    cases i using Fin.cases with
    | zero => exact le_max_left _ _
    | succ j => exact (hv j).trans (le_max_right _ _)

theorem buildOps_input (v : Fin N → ℚ) (hN : 0 < N) (q : ℚ) (b : ℕ) :
    let w := inputWidth v q
    buildOps v hN q b ≤ N * (6 * (3 * w + 20) + 8 + Coin.polynomial (3 * w + 20 + b)) :=
  buildOps_bound v hN q b
    (fun i => (Coin.hasWidth_iff ..).mpr ((inputWidth_bounds v q).1 i))
    ((Coin.hasWidth_iff ..).mpr (inputWidth_bounds v q).2)

end Preparation

section Search

/-- Count one cumulative comparison per row visited, stopping at the same
strict inequality as the executable scan. -/
def comparisons : {n : ℕ} → (Fin n → ℕ) → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | _ + 1, A, base, t =>
    let next := base + A Weights.Pure.first
    if t < next then 1 else comparisons (fun i => A i.succ) next t + 1

theorem comparisons_eq (A : Fin N → ℕ) (base t : ℕ)
    (lo : base ≤ t) (hi : t < base + Weights.Pure.total A) :
    comparisons A base t = (Weights.Pure.scan A base t lo hi).val + 1 := by
  induction N generalizing base with
  | zero => exact (Nat.not_lt_of_ge lo hi).elim
  | succ n ih =>
    rw [comparisons, Weights.Pure.scan]
    split
    · rfl
    · rename_i h
      rw [ih _ _ (Nat.le_of_not_lt h) (Nat.lt_of_lt_of_eq hi (Nat.add_assoc _ _ _).symm)]
      rfl

/-- An exhausted string does not run the cumulative scan. -/
def searchComparisons (t : Table N) (bits : Tape t r) : ℕ :=
  match attempt t bits with
  | none => 0
  | some j => comparisons (lookup t) 0 j.val

theorem searchComparisons_eq (t : Table N) (bits : Tape t r) (fallback : Fin N) :
    searchComparisons t bits =
      if (attempt t bits).isSome then (drawIndex t fallback bits).val + 1 else 0 := by
  have hd := draw_eq t fallback id bits
  change drawIndex t fallback bits = _ at hd
  rw [searchComparisons, hd]
  cases attempt t bits with
  | none => rfl
  | some j =>
    exact comparisons_eq (lookup t) 0 j.val (Nat.zero_le _)
      (Nat.lt_of_lt_of_eq j.isLt (Nat.zero_add _).symm)

theorem searchComparisons_le (t : Table N) (bits : Tape t r) (fallback : Fin N) :
    searchComparisons t bits ≤ N := by
  rw [searchComparisons_eq t bits fallback]
  split
  · exact (drawIndex t fallback bits).isLt
  · exact Nat.zero_le _

/-- Reuse the same array across any number of tape strings. -/
def drawMany (t : Table N) (fallback : Fin N) (f : Fin N → P)
    (tapes : List (Tape t r)) : List P := tapes.map (draw t fallback f)

/-- The number of ticket comparisons across repeated samples, excluding
the separate summation of the integer array and the attempt tests. -/
theorem repeated_search_bound (t : Table N) (fallback : Fin N) (f : Fin N → P)
    (tapes : List (Tape t r)) :
    (drawMany t fallback f tapes).length = tapes.length ∧
      (tapes.map (searchComparisons t)).sum ≤ tapes.length * N := by
  refine ⟨List.length_map _, (List.sum_le_length_nsmul _ N ?_).trans_eq ?_⟩
  · intro x hx
    obtain ⟨bits, _, rfl⟩ := List.mem_map.mp hx
    exact searchComparisons_le t bits fallback
  · rw [List.length_map, smul_eq_mul]

end Search

end CVPRelease.Suffix
