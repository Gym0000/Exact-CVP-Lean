import ExactCVP.ReleaseScalarBoundsCandidate

/-!
# Executable arithmetic on packed attempt blocks

An index forms the high bits, and a coin draw forms the low bits. Each
pair fits in exactly the reserved block width, with zero padding allowed.
The cap is applied to the input list before running first-success rejection.
-/

namespace CVPRelease.ScalarBounds

open GDD.Sampling

def packBlock (h i u : ℕ) : ℕ := Nat.pow 2 h * i + u

def blockIndex (h z : ℕ) : ℕ := z / Nat.pow 2 h

def blockCoin (h z : ℕ) : ℕ := z % Nat.pow 2 h

theorem blockIndex_pack {h u : ℕ} (hu : u < 2 ^ h) (i : ℕ) :
    blockIndex h (packBlock h i u) = i := by
  simp only [blockIndex, packBlock, Nat.pow_eq, Nat.mul_add_div (by positivity : 0 < 2 ^ h),
    Nat.div_eq_of_lt hu, Nat.add_zero]

theorem blockCoin_pack {h u : ℕ} (hu : u < 2 ^ h) (i : ℕ) :
    blockCoin h (packBlock h i u) = u := by
  simp only [blockCoin, packBlock, Nat.pow_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]

theorem pack_split (h z : ℕ) : packBlock h (blockIndex h z) (blockCoin h z) = z :=
  Nat.div_add_mod _ _

theorem pack_size {s h i u : ℕ} (hi : i < 2 ^ s) (hu : u < 2 ^ h) :
    (packBlock h i u).size ≤ s + h := by
  rw [Nat.size_le, packBlock, Nat.pow_eq, pow_add, mul_comm (2 ^ s)]
  calc
    _ < 2 ^ h * i + 2 ^ h := Nat.add_lt_add_left hu _
    _ = 2 ^ h * (i + 1) := (Nat.mul_succ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hi

theorem split_size {s h z : ℕ} (hz : z.size ≤ s + h) :
    (blockIndex h z).size ≤ s ∧ (blockCoin h z).size ≤ h := by
  rw [Nat.size_le, Nat.size_le, blockIndex, blockCoin, Nat.pow_eq,
    Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ h), ← pow_add]
  exact ⟨Nat.size_le.mp hz, Nat.mod_lt _ (by positivity)⟩

/-- Saturation preserves all comparisons against h-bit draws, including
a coin with acceptance probability one, whose numerator needs h+1 bits. -/
def threshold (h n : ℕ) : ℕ := min n (Nat.pow 2 h)

theorem threshold_size (h n : ℕ) : (threshold h n).size ≤ h + 1 := by
  rw [threshold, Nat.pow_eq, ← Nat.size_pow]
  exact Nat.size_le_size (min_le_right _ _)

theorem lt_threshold {h u : ℕ} (hu : u < 2 ^ h) (n : ℕ) : u < threshold h n ↔ u < n := by
  rw [threshold, Nat.pow_eq, lt_min_iff, and_iff_left hu]

/-- One block performs at most one candidate lookup and one numerator query. -/
def step (q c : ℚ) (p h : ℕ) (a : ℤ → ℕ) (z : ℕ) : Option ℤ :=
  match decode q c p (blockIndex h z) with
  | none => none
  | some k => if blockCoin h z < threshold h (a k) then some k else none

theorem step_mem {q c : ℚ} {p h z : ℕ} {k : ℤ} {a : ℤ → ℕ} (hq : 0 < q)
    (hs : step q c p h a z = some k) :
    k ∈ scalarWindow (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)) := by
  unfold step at hs
  cases hd : decode q c p (blockIndex h z) with
  | none => simp [hd] at hs
  | some t =>
    rw [hd] at hs
    simp only [ite_eq_iff, Option.some.injEq, reduceCtorEq, and_false, or_false] at hs
    exact hs.2 ▸ decode_mem hq hd

theorem step_eq {q : ℚ} (hq : 0 < q) (c : ℚ) (p h : ℕ) (a : ℤ → ℕ)
    (u : Fin (2 ^ scalarIndexBits (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p))) ×
      Fin (2 ^ h)) :
    step q c p h a (packBlock h u.1.val u.2.val) =
      scalarAttemptBits (.shifted c) (scalarCeilWidth q) (scalarBudgetT (1 / 2 ^ p)) h a u := by
  rw [step, blockIndex_pack u.2.isLt, blockCoin_pack u.2.isLt, decode_eq hq, scalarAttemptBits]
  by_cases hi : u.1.val < scalarWindowCount (.shifted c) (scalarCeilWidth q)
      (scalarBudgetT (1 / 2 ^ p))
  · simp only [hi, ite_true, lt_threshold u.2.isLt]
  · simp only [hi, ite_false]

/-- The count includes an unsuccessful last block and a successful last block alike. -/
def runBlocks (f : ℕ → Option ℤ) (m : ℤ) : List ℕ → ℕ × ℤ
  | [] => (0, m)
  | z :: zs =>
    match f z with
    | some k => (1, k)
    | none =>
      let r := runBlocks f m zs
      (r.1 + 1, r.2)

def run (q c : ℚ) (p h : ℕ) (a : ℤ → ℕ) (zs : List ℕ) : ℕ × ℤ :=
  runBlocks (step q c p h a) (nearest c) (zs.take (attempts p))

theorem runBlocks_eq (f : ℕ → Option ℤ) (m : ℤ) (zs : List ℕ) :
    runBlocks f m zs = firstAccepted f m zs := by
  induction zs with
  | nil => rw [runBlocks, firstAccepted_nil_eq]
  | cons z zs ih =>
    rw [runBlocks, firstAccepted_cons_eq, ih]
    cases f z <;> rfl

theorem firstAccepted_map {α β : Type} (f : ℕ → Option α) (g : β → Option α) (m : α)
    (pack : β → ℕ) (he : ∀ u, f (pack u) = g u) (us : List β) :
    firstAccepted f m (us.map pack) = firstAccepted g m us := by
  induction us with
  | nil => rw [List.map_nil, firstAccepted_nil_eq, firstAccepted_nil_eq]
  | cons u us ih =>
    rw [List.map_cons, firstAccepted_cons_eq, firstAccepted_cons_eq, he, ih]

/-- For GDD bit blocks, the executable runner agrees on both count and value.
An overlong list is truncated to the actual cap. -/
theorem run_eq {q : ℚ} (hq : 0 < q) (c : ℚ) (p h : ℕ) (a : ℤ → ℕ)
    (us : List (Fin (2 ^ scalarIndexBits (.shifted c) (scalarCeilWidth q)
      (scalarBudgetT (1 / 2 ^ p))) × Fin (2 ^ h))) :
    run q c p h a (us.map (fun u => packBlock h u.1.val u.2.val)) =
      firstAccepted (scalarAttemptBits (.shifted c) (scalarCeilWidth q)
        (scalarBudgetT (1 / 2 ^ p)) h a) (ScalarDomain.shifted c).mode
          (us.take (scalarBudgetJ (scalarBudgetT (1 / 2 ^ p)))) := by
  rw [run, ← List.map_take, runBlocks_eq, nearest_eq, scalarBudgetJ_dyadic]
  exact firstAccepted_map _ _ _ _ (step_eq hq c p h a) _

theorem run_bounds {q c : ℚ} {w p : ℕ} (hq : 0 < q) (hw : ratBits q ≤ w)
    (hc : ratBits c ≤ w) (hp : 1 ≤ p) (h : ℕ) (a : ℤ → ℕ) (zs : List ℕ) :
    let r := run q c p h a zs
    r.1 ≤ min (attempts p) zs.length ∧ CandidateBounds q c w p r.2 := by
  dsimp only
  rw [run, runBlocks_eq, nearest_eq, ← List.length_take]
  refine ⟨firstAccepted_count_le _ _ _, candidate_bounds hq hw hc hp ?_⟩
  exact firstAccepted_mem _ _ _ (scalarMode_mem_window _ (scalarCeilWidth_pos _)
    (scalarBudgetT_pos _)) (fun _ _ _ hs => step_mem hq hs)

theorem run_tape_le {q c : ℚ} {w p : ℕ} (hq : 0 < q) (hw : ratBits q ≤ w)
    (hc : ratBits c ≤ w) (hp : 1 ≤ p) (a : ℤ → ℕ) (zs : List ℕ) :
    (run q c p (coinBits p) a zs).1 * (indexBits q c p + coinBits p) ≤ tapeBound w p := by
  have ht := (run_bounds hq hw hc hp (coinBits p) a zs).1.trans (min_le_left _ _)
  exact (Nat.mul_le_mul_right _ ht).trans (tapeBits_le c hq hw hp)

end CVPRelease.ScalarBounds
