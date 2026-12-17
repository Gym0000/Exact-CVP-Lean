import ExactCVP.ReleaseVote
import ExactCVP.ReleaseWalk

/-!
# Signed block search using a single closed triangle RAM

This accounts for the solver calls on every legal transcript. The host
arithmetic, linking overhead and storage are separate implementation goals.
-/
namespace CVPRelease.Signed
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open scoped ENNReal

/-- A precision for all 28 forward queries in every bit position. -/
def precision (h : ℕ) : ℕ := h.log2 + 12

theorem precision_budget (h : ℕ) :
    28 * (h : ℝ) * (1 / (2:ℝ)^precision h) ≤ 1/48 := by
  have hh : h < 2^(h.log2+1) := Nat.lt_log2_self
  have h' : (h:ℝ) < (2:ℝ)^(h.log2+1) := by exact_mod_cast hh
  rw [precision, show h.log2+12 = h.log2+1+11 by omega, pow_add _ (h.log2+1),
    ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

noncomputable section
variable {N P : ℕ} (Z : FasterSVP.RAM.Program) (T : ℕ → ℕ)

def wire (q : Walk.Query P) := Spec.zwtBits q.1 q.2.1 q.2.2

def oracle (P k : ℕ) : Walk.Kernel P :=
  fun q => Vote.boosted Z (wire q) (T P) k

/-- All legal calls, including off-path calls, run the same machine. -/
def Calls : Prop :=
  ∀ (P : ℕ) (q : Walk.Query P), Walk.Valid q → ∃ b : Bool, (b = true ↔ Walk.Yes q) ∧
    Vote.DecisionGuarantee Z (wire q) (T P) (fun _ => True) b

theorem calls_of_triangle {δ : ℝ} (hz : Spec.Triangle Z δ) :
    ∃ T K, 0 < (K:ℕ) ∧ (∀ P : ℕ, 2 ≤ P → ((T P : ℕ):ℝ) ≤ K * (P:ℝ)^((3:ℝ)-δ)) ∧
      Calls Z T := by
  obtain ⟨τ, K, hp, hr, _, sol⟩ := Vote.triangle_uniform hz
  refine ⟨τ, K, hp, hr, ?_⟩
  intro p q hq
  exact sol p q.1 q.2.1 q.2.2 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2

variable {Z T}

theorem Calls.accurate (calls : Calls Z T) (P k : ℕ) :
    Walk.Accurate (oracle Z T P k) (1 / (2:ℝ)^k) := by
  intro q hq
  obtain ⟨b, correct, cert⟩ := calls P q hq
  have event : {v : Bool | ¬(v = true ↔ Walk.Yes q)} = {v | v ≠ b} := by
    ext v
    simp only [Set.mem_ofPred_eq, ← correct]
    cases v <;> cases b <;> decide
  rw [event, ← Vote.error_eq_event]
  have h := ENNReal.toReal_mono (by finiteness) (cert.boostedError k)
  simpa only [oracle, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat] using h

theorem Calls.returning (calls : Calls Z T) (q : Walk.Query P) (hq : Walk.Valid q)
    (k : ℕ) (b : Bool) (hb : b ∈ (oracle Z T P k q).support) :
    ∃ ss, Vote.PathBounds Z (wire q) (T P) (Vote.repetitions k) (fun _ => True) ss ∧
      Vote.pathVote (fun s => s.mem) ss = b := by
  obtain ⟨_, _, cert⟩ := calls P q hq
  unfold oracle Vote.boosted at hb
  rw [Vote.repeated_eq_paths] at hb
  obtain ⟨ss, hs, rfl⟩ := (PMF.mem_support_map_iff ..).mp hb
  exact ⟨ss, cert.allPaths _ _ hs, rfl⟩

def law (Z : FasterSVP.RAM.Program) (T : ℕ → ℕ) (hN : 0 < N) (A B C : Edge N) :=
  let h := height (encode A B C)
  Walk.signedPMF hN A B C (oracle Z T (padSize N h) (precision h))

theorem Calls.hit (calls : Calls Z T) (hN : 0 < N) (A B C : Edge N) :
    let p := decode hN (minimum (encode A B C) 0)
    Walk.First A B C p ∧ 2/3 ≤ (law Z T hN A B C (some p)).toReal :=
  Walk.signed_two_thirds hN A B C (calls.accurate _ _) (precision_budget _)

theorem Calls.paths (calls : Calls Z T) (hN : 0 < N) (A B C : Edge N)
    {out : Option (Coord N)} (ho : out ∈ (law Z T hN A B C).support) :
    let h := height (encode A B C)
    let side := padSize N h
    let reps := Vote.repetitions (precision h)
    ∃ r xs, ((Walk.signedTrial hN A B C).plan r).Trace xs out ∧
      xs.length * reps ≤ 28 * h * reps ∧
      ∀ qb ∈ xs, Walk.Valid qb.1 ∧ ∃ ss,
        Vote.PathBounds Z (wire qb.1) (T side) reps (fun _ => True) ss ∧
          Vote.pathVote (fun s => s.mem) ss = qb.2 := by
  intro h side reps
  unfold law at ho
  obtain ⟨r, xs, ht, hn, legal⟩ := Walk.signed_support hN A B C ho
  refine ⟨r, xs, ht, Nat.mul_le_mul_right reps hn, ?_⟩
  intro qb hm
  obtain ⟨valid, returned⟩ := legal qb hm
  exact ⟨valid, calls.returning (P:=padSize N (height (encode A B C))) qb.1 valid (precision (height (encode A B C))) qb.2 returned⟩

end
end CVPRelease.Signed
