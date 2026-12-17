import ExactCVP.ReleaseForcedArithmetic
import ExactCVP.ReleaseForcedLaw

/-! # A single-call program and its probability semantics

The program accumulates each dot product as an unreduced fraction and reduces it
once to construct a rational entry. The entire query builder and response map use
operations that have no axiomatic dependencies. The PMF semantics are proved separately.
-/

namespace CVPRelease.Forced

open GDD.Lattice GDD.External GDD.External.SD16

variable {n p : ℕ}

/-- An unreduced fraction. The builder proves every denominator positive. -/
structure Entry where
  num : ℤ
  den : ℕ

/-- Add a rational column entry times an integer weight to the accumulator. -/
def Entry.addScaled (q : ℚ) (a : ℤ) (t : Entry) : Entry :=
  ⟨q.num * a * (t.den : ℤ) + t.num * (q.den : ℤ), q.den * t.den⟩

/-- Mathematical value of the accumulator. -/
def Entry.value (t : Entry) : ℚ := (t.num : ℚ) / t.den

/-- Reduce the accumulator to a rational. The checks supply the two invariants
of Lean's rational constructor. A positive input denominator always passes. -/
def Entry.toRat (t : Entry) : ℚ :=
  let g := t.num.natAbs.gcd t.den
  let a := t.num / (g : ℤ)
  let b := t.den / g
  if h : b ≠ 0 ∧ a.natAbs.Coprime b then ⟨a, b, h.1, h.2⟩
  else ⟨0, 1, fun h => Nat.noConfusion h, rfl⟩

theorem Entry.toRat_eq (t : Entry) (ht : 0 < t.den) : t.toRat = t.value := by
  have hg := Nat.gcd_pos_of_pos_right t.num.natAbs ht
  have h1 := (Nat.div_gcd_pos_of_pos_right t.num.natAbs ht).ne'
  have h2 : (t.num / (↑(t.num.natAbs.gcd t.den) : ℤ)).natAbs.Coprime
      (t.den / t.num.natAbs.gcd t.den) := by
    rw [Int.natAbs_ediv_of_dvd (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)), Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd hg
  rw [value, ← Rat.mkRat_eq_div, ← Rat.normalize_eq_mkRat ht.ne', Rat.normalize_eq]
  unfold toRat
  dsimp only
  rw [dite_eq_left (And.intro h1 h2)]

theorem Entry.addScaled_spec (q : ℚ) (a : ℤ) {t : Entry} (ht : 0 < t.den) :
    0 < (addScaled q a t).den ∧ (addScaled q a t).value = q * (a : ℚ) + t.value := by
  have hq := Nat.pos_of_ne_zero q.den_ne_zero
  refine ⟨Nat.mul_pos hq ht, ?_⟩
  simp only [value, addScaled, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  conv_rhs =>
    lhs
    lhs
    rw [← Rat.num_div_den q]
  field_simp

/-- One row of the input times one column of the integer change. -/
def computeEntry (b : Fin n → ℚ) (d : Coeff n) : Entry :=
  (List.finRange n).foldr (fun k => Entry.addScaled (b k) (d k)) ⟨0, 1⟩

theorem computeEntry_spec (b : Fin n → ℚ) (d : Coeff n) :
    0 < (computeEntry b d).den ∧ (computeEntry b d).value = ∑ k, b k * (d k : ℚ) := by
  induction n with
  | zero => simp [computeEntry, Entry.value]
  | succ n ih =>
    have h := ih (fun k => b k.succ) (fun k => d k.succ)
    rw [Fin.sum_univ_succ, ← h.2]
    unfold computeEntry
    rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
    exact Entry.addScaled_spec _ _ h.1

/-- Build the request in the order in which the solver will report coefficients. -/
def computeQuery (B : RatMatrix n) (D : IntMatrix n) : RatMatrix n :=
  fun i j => (computeEntry (B i) (fun k => D k j)).toRat

theorem computeQuery_eq (B : RatMatrix n) (D : IntMatrix n) :
    computeQuery B D = query B D := by
  ext i j
  rw [query, Matrix.mul_apply]
  have h := computeEntry_spec (B i) (fun k => D k j)
  exact (Entry.toRat_eq _ h.1).trans h.2

/-- A rejected pivot makes no call. Otherwise save the exact matrix used to
construct the request, for use when the reply arrives. -/
def prepare (B : RatMatrix n) (z : GFH.Residues n p) : Option (IntMatrix n × RatMatrix n) :=
  (computeChange z).map fun D => (D, computeQuery B D)

theorem prepare_eq [NeZero p] (B : RatMatrix n) (z : GFH.Residues n p) :
    (prepare B z).map Prod.snd = rationalKernelQuery B z := by
  rw [prepare, computeChange_eq, rationalKernelQuery]
  cases kernelChange z with
  | none => rfl
  | some D => exact congrArg some (computeQuery_eq B D)

/-- Every concrete request has a nonsingular rational basis. Its
columns represent the congruence kernel inside the original lattice. -/
theorem prepare_legal [NeZero p] {B : RatMatrix n} (hB : B.det ≠ 0)
    {z : GFH.Residues n p} {D : IntMatrix n} {Q : RatMatrix n} (h : prepare B z = some (D, Q)) :
    kernelChange z = some D ∧ Q = query B D ∧
      ∃ hQ : Q.det ≠ 0, (Basis.ofRat Q hQ).points = kernelLattice (Basis.ofRat B hB) z := by
  have he : rationalKernelQuery B z = some Q := by
    rw [← prepare_eq B z, h]
    rfl
  rw [prepare, computeChange_eq] at h
  obtain ⟨D', hD, heq⟩ := Option.map_eq_some_iff.mp h
  cases heq
  exact ⟨hD, computeQuery_eq _ _, rationalKernelQuery_correct hB he⟩

/-- Single-call program, parameterized by the result container, its point mass and
pushforward operations, and one service. The zero fallback never invokes the service. -/
def program {R : Type*} (B : RatMatrix n) (z : GFH.Residues n p)
    (pureResult : Coeff n → R) (mapResult : (Coeff n → Coeff n) → R → R)
    (service : RatMatrix n → R) : R :=
  match prepare B z with
  | none => pureResult (fun _ => 0)
  | some (D, Q) => mapResult (computeDecode D) (service Q)

/-- Instantiating the program with the single rational SVP service gives exactly
the law used in the isolation proof, on all positive moduli. -/
theorem program_output [NeZero p] (S : Solver n) (B : RatMatrix n) (z : GFH.Residues n p) :
    program B z PMF.pure PMF.map S = output S B z := by
  rw [program, prepare, computeChange_eq, output]
  cases kernelChange z with
  | none => rfl
  | some D =>
    dsimp only [Option.map]
    rw [computeDecode_eq, computeQuery_eq]

end CVPRelease.Forced
