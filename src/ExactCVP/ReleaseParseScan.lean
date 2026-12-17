import ExactCVP.ReleaseParseFrame

/-!
# A bit-at-a-time specification for the structured subroutine

The dynamic-destination version scans the entire declared interval, including
the rest of a truncated field. A record is committed only on its sign bit.
-/

namespace CVPRelease.Parse.Dynamic

open CVPBase.Encoding
open LinftySVP.Algorithm (bits)

/-- A unary prefix of length k, or k digits still due before the sign. -/
inductive Phase where
  | unary (k : ℕ)
  | body (k : ℕ) (acc : ℤ)

def Phase.count : Phase → ℕ
  | .unary k | .body k _ => k

def Phase.acc : Phase → ℤ
  | .unary _ => 0
  | .body _ z => z

def Phase.header : Phase → ℤ
  | .unary _ => 1
  | .body _ _ => 0

def Phase.clean : Phase → ℤ
  | .unary 0 => 1
  | _ => 0

/-- The logical contents of the already committed cells and the partial record. -/
structure Scan where
  phase : Phase
  out : List ℤ

def digit (b : Bool) : ℤ := if b then 1 else 0

def shift (z : ℤ) (b : Bool) := 2 * z + digit b

def signed (z : ℤ) (b : Bool) := if b then -z else z

def push (q : Scan) (b : Bool) : Scan :=
  match q.phase with
  | .unary k => ⟨if b then .unary (k+1) else .body k 0, q.out⟩
  | .body (k+1) z => ⟨.body k (shift z b), q.out⟩
  | .body 0 z => ⟨.unary 0, q.out ++ [signed z b]⟩

def start : Scan := ⟨.unary 0, []⟩

/-- Resource invariant after consuming i of the source bits. -/
structure Small (i : ℕ) (q : Scan) : Prop where
  count : q.phase.count ≤ i
  acc : bits q.phase.acc ≤ i
  length : q.out.length ≤ i

variable {q : Scan} {i k : ℕ} {xs tail : List Bool} {fs : List Signed}

theorem shift_width (z : ℤ) (b : Bool) : bits (shift z b) ≤ bits z + 1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have : z.natAbs < 2 ^ bits z := Nat.lt_size_self _
  cases b <;> simp only [shift, digit, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem Small.push (h : Small i q) (b : Bool) : Small (i + 1) (Dynamic.push q b) := by
  obtain ⟨cnt, mag, len⟩ := h
  have zero : bits 0 = 0 := rfl
  obtain ⟨p, zs⟩ := q
  cases p with
  | unary k =>
    cases b <;> constructor <;>
      simp [Dynamic.push, Phase.count, Phase.acc] at * <;> omega
  | body k z =>
    have := shift_width z b
    cases k <;> constructor <;>
      simp [Dynamic.push, Phase.count, Phase.acc] at * <;> omega

theorem fold_small (xs : List Bool) (h : Small i q) :
    Small (i + xs.length) (xs.foldl push q) := by
  induction xs generalizing i q with
  | nil => exact h
  | cons b xs ih =>
    rw [List.foldl_cons, List.length_cons, show i + (xs.length + 1) = i + 1 + xs.length by omega]
    exact ih (h.push b)

theorem out_mono (q : Scan) (xs : List Bool) : q.out.length ≤ (xs.foldl push q).out.length := by
  induction xs generalizing q with
  | nil => exact le_rfl
  | cons b xs ih =>
    apply Nat.le_trans _ (ih (push q b))
    obtain ⟨p, zs⟩ := q
    cases p with
    | unary => exact le_rfl
    | body k z => cases k <;> simp [push]

private theorem unary_fold (n k : ℕ) (zs : List ℤ) :
    (List.replicate n true).foldl push ⟨.unary k, zs⟩ = ⟨.unary (k + n), zs⟩ := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons]
    change (List.replicate n true).foldl push ⟨.unary (k + 1), zs⟩ = _
    rw [ih, show k + 1 + n = k + (n + 1) by omega]

private theorem digit_fold (bs : List Bool) (z : ℤ) (zs : List ℤ) :
    bs.foldl push ⟨.body bs.length z, zs⟩ = ⟨.body 0 (bs.foldl shift z), zs⟩ := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih => exact ih (shift z b)

theorem wire_fold (f : Signed) (zs : List ℤ) :
    f.wire.foldl push ⟨.unary 0, zs⟩ = ⟨.unary 0, zs ++ [f.integer]⟩ := by
  rw [Signed.wire, List.foldl_append, unary_fold, Nat.zero_add, List.foldl_cons,
    List.foldl_append]
  have delim : push ⟨.unary f.digits.length, zs⟩ false = ⟨.body f.digits.length 0, zs⟩ := rfl
  rw [delim, digit_fold]
  rfl

theorem pack_fold (fs : List Signed) (zs : List ℤ) :
    (pack fs).foldl push ⟨.unary 0, zs⟩ = ⟨.unary 0, zs ++ fs.map Signed.integer⟩ := by
  induction fs generalizing zs with
  | nil => simp
  | cons f fs ih => simp [List.foldl_append, wire_fold, ih]

private theorem short_body (bs : List Bool) (k : ℕ) (z : ℤ) (zs : List ℤ) (short : bs.length ≤ k) :
    let q := bs.foldl push ⟨.body k z, zs⟩
    q.out = zs ∧ q.phase.clean = 0 := by
  induction bs generalizing k z with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    rw [List.length_cons] at short
    cases k with
    | zero => omega
    | succ k => exact ih k (shift z b) (by omega)

private theorem short_unary (bs : List Bool) (k : ℕ) (zs : List ℤ)
    (short : bs.length ≤ k + 1) (pos : 0 < k + bs.length) :
    let q := bs.foldl push ⟨.unary k, zs⟩
    q.out = zs ∧ q.phase.clean = 0 := by
  induction bs generalizing k with
  | nil =>
    cases k with
    | zero => contradiction
    | succ => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    rw [List.length_cons] at short
    cases b with
    | false => exact short_body bs k 0 zs (by omega)
    | true => exact ih (k + 1) (by omega) (by omega)

/-- The two algorithms agree on which records were committed and on
framing success. Their cursor positions on rejection need not coincide. -/
theorem scan_result (fr : Framing xs fs tail) :
    (xs.foldl push start).out = fs.map Signed.integer ∧
      (xs.foldl push start).phase.clean = if tail = [] then 1 else 0 := by
  rw [fr.wire, start, List.foldl_append, pack_fold, List.nil_append]
  rcases fr.ending with empty | tr
  · rw [empty]
    exact ⟨rfl, rfl⟩
  obtain ⟨ne, k, rest, eq, _, short⟩ := tr
  rw [ite_eq_right ne, eq, List.foldl_append, unary_fold, Nat.zero_add]
  have pos := List.length_pos_iff.mpr ne
  rw [eq, List.length_append, List.length_replicate] at pos
  exact short_unary rest k _ short pos

end CVPRelease.Parse.Dynamic

#print axioms CVPRelease.Parse.Dynamic.push
#print axioms CVPRelease.Parse.Dynamic.scan_result
#print axioms CVPRelease.Parse.Dynamic.fold_small
