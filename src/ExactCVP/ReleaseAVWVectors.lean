module

public import ExactCVP.ReleaseAVWMinimum
public import CVPBase.Arithmetic.SquaredDistance
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# From three rectangular rational tables to balanced signed trials

One random multiplier is shared inside each block. For the global optimum
only a block containing it needs a successful trial. Padding can repeat a
real record but never creates a spurious objective value. This file counts
draws, without assuming a free random-integer or a word-RAM simulation.
-/

@[expose] public section
namespace CVP.Checks.AVW.Vectors

open EndStatement HighBits Minimum CVPBase.Distance

variable {a b c n d : ℕ}
abbrev Table (a d : ℕ) := Fin a → Fin d → ℚ
abbrev TripleIndex (a b c : ℕ) := Fin a × Fin b × Fin c

def score (X : Table a d) (Y : Table b d) (Z : Table c d) (p : TripleIndex a b c) : ℚ :=
  ∑ r, (X p.1 r + Y p.2.1 r + Z p.2.2 r)^2

def FitsDen (D : ℕ) (X : Table a d) : Prop := ∀ i r, (X i r).den ∣ D

def pair (D : ℕ) (X Y : Table n d) : Edge n := fun i j =>
  ∑ r, ((clear D (X i r))^2 + 2 * clear D (X i r) * clear D (Y j r))

theorem pair_eq {D : ℕ} {X Y Z : Table n d}
    (hx : FitsDen D X) (hy : FitsDen D Y) (hz : FitsDen D Z) (p : Coord n) :
    (original (pair D X Y) (pair D Y Z) (pair D Z X) p : ℚ) =
      (D : ℚ)^2 * score X Y Z p := by
  simp only [original, total, pair, score, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [clear_eq _ (hx _ _), clear_eq _ (hy _ _), clear_eq _ (hz _ _)]
  ring

def chunks (a n : ℕ) := (a - 1) / n + 1

/-- An out-of-range position repeats the final entry. -/
def liftIndex (ha : 0 < a) (i : Fin (chunks a n)) (p : Fin n) : Fin a :=
  ⟨min (i.val*n + p.val) (a-1), by omega⟩

theorem covers (ha : 0 < a) (hn : 0 < n) (z : Fin a) :
    ∃ i : Fin (chunks a n), ∃ p : Fin n, liftIndex ha i p = z := by
  have h : z.val / n ≤ (a-1)/n := Nat.div_le_div_right (by omega)
  refine ⟨⟨z.val/n, Nat.lt_succ_of_le h⟩, ⟨z.val%n, Nat.mod_lt _ hn⟩, Fin.ext ?_⟩
  change min (z.val/n*n + z.val%n) (a-1) = z.val
  rw [Nat.div_add_mod' z.val n, min_eq_left (by omega)]

theorem chunks_le (hn : 0 < n) (ha : n ≤ a) : chunks a n * n ≤ 2*a := by
  rw [chunks, Nat.succ_mul]
  have := Nat.div_mul_le_self (a-1) n
  omega

theorem cost_blocks (hn : 0 < n) (ha : n ≤ a) (hb : n ≤ b) (hc : n ≤ c) :
    chunks a n * chunks b n * chunks c n * n^3 ≤ 8*(a*b*c) := by
  calc
    _ = (chunks a n * n) * (chunks b n * n) * (chunks c n * n) := by ring
    _ ≤ 2*a * (2*b) * (2*c) := Nat.mul_le_mul
      (Nat.mul_le_mul (chunks_le hn ha) (chunks_le hn hb)) (chunks_le hn hc)
    _ = _ := by ring

abbrev Group (a b c n : ℕ) := TripleIndex (chunks a n) (chunks b n) (chunks c n)

def liftTriple (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (g : Group a b c n) (p : Coord n) : TripleIndex a b c :=
  (liftIndex ha g.1 p.1, liftIndex hb g.2.1 p.2.1, liftIndex hc g.2.2 p.2.2)

theorem covers_triple (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn : 0 < n)
    (z : TripleIndex a b c) :
    ∃ g : Group a b c n, ∃ p : Coord n, liftTriple ha hb hc g p = z := by
  obtain ⟨i, x, hx⟩ := covers ha hn z.1
  obtain ⟨j, y, hy⟩ := covers hb hn z.2.1
  obtain ⟨k, w, hw⟩ := covers hc hn z.2.2
  exact ⟨(i,j,k), (x,y,w), by simp [liftTriple, hx, hy, hw]⟩

/-- If a block contains a globally optimal triple, at least 11/16 of
its draws produce global optima. The accepted word queries all use the
same code, including the queries of unsuccessful trials. -/
theorem optimal_block {code : List Instr} {slope : ℕ} {T : ℕ → ℕ}
    (sol : Decides code slope T) {X : Table a d} {Y : Table b d} {Z : Table c d}
    {D : ℕ} (hD : 0 < D) (hX : FitsDen D X) (hY : FitsDen D Y) (hZ : FitsDen D Z)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn : 0 < n)
    (z : TripleIndex a b c) (minim : ∀ p, score X Y Z z ≤ score X Y Z p) :
    ∃ g : Group a b c n,
      let A := pair D (X ∘ liftIndex ha g.1) (Y ∘ liftIndex hb g.2.1)
      let B := pair D (Y ∘ liftIndex hb g.2.1) (Z ∘ liftIndex hc g.2.2)
      let C := pair D (Z ∘ liftIndex hc g.2.2) (X ∘ liftIndex ha g.1)
      let h := height (encode A B C)
      let M := (padSize n h)^10 * 2^(h+3)
      SignedTrial code slope T hn A B C ∧
      11*M ≤ 16*((List.range M).countP (success hn A B C code slope T)) ∧
      ∀ r, success hn A B C code slope T r = true →
        ∃ p, solve hn A B C r code slope T = some p ∧
          ∀ q, score X Y Z (liftTriple ha hb hc g p) ≤ score X Y Z q := by
  obtain ⟨g, p, hp⟩ := covers_triple ha hb hc hn z
  refine ⟨g, ?_⟩
  intro A B C h M
  have cert := signed_trial_of_decides sol hn A B C
  refine ⟨cert, cert.success_count, ?_⟩
  intro r good
  obtain ⟨w, ok, hw⟩ := (success_iff ..).mp good
  refine ⟨w, ok, fun q => le_trans ?_ (minim q)⟩
  have id (j : Coord n) :
      (original A B C j : ℚ) = (D : ℚ)^2 * score X Y Z (liftTriple ha hb hc g j) :=
    pair_eq (X := X ∘ liftIndex ha g.1) (Y := Y ∘ liftIndex hb g.2.1)
      (Z := Z ∘ liftIndex hc g.2.2) (fun i => hX _) (fun i => hY _) (fun i => hZ _) j
  have le : (original A B C w : ℚ) ≤ original A B C p := by exact_mod_cast hw p
  rw [id w, id p, hp] at le
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (D : ℚ)^2)).mp le

/-- A fixed block layout never depends on knowing the optimum. Each
attempt produces an index into the original, possibly unequal tables. -/
def attempt (code : List Instr) (slope : ℕ) (T : ℕ → ℕ)
    (X : Table a d) (Y : Table b d) (Z : Table c d) (D : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn : 0 < n)
    (g : Group a b c n) (r : ℕ) : Option (TripleIndex a b c) :=
  let x := X ∘ liftIndex ha g.1
  let y := Y ∘ liftIndex hb g.2.1
  let z := Z ∘ liftIndex hc g.2.2
  (solve hn (pair D x y) (pair D y z) (pair D z x) r code slope T).map (liftTriple ha hb hc g)

/-- At least 11/16 of the draws in one of the enumerated blocks certify
a global minimum in the original rational objective. No conditioning on
the other blocks is needed. The existential block is used only in the proof. -/
theorem rectangular (h19 : Theorem_19) :
    ∃ (code : List Instr) (slope : ℕ) (T : ℕ → ℕ), BigO T (3 - ε_T) ∧
    ∀ {a b c d n : ℕ} (X : Table a d) (Y : Table b d) (Z : Table c d)
      (D : ℕ), 0 < D → FitsDen D X → FitsDen D Y → FitsDen D Z →
      ∀ (hn : 0 < n) (ha : n ≤ a) (hb : n ≤ b) (hc : n ≤ c),
      chunks a n * chunks b n * chunks c n * n^3 ≤ 8*(a*b*c) ∧
      ∃ g : Group a b c n,
        let A := pair D (X ∘ liftIndex (hn.trans_le ha) g.1) (Y ∘ liftIndex (hn.trans_le hb) g.2.1)
        let B := pair D (Y ∘ liftIndex (hn.trans_le hb) g.2.1) (Z ∘ liftIndex (hn.trans_le hc) g.2.2)
        let C := pair D (Z ∘ liftIndex (hn.trans_le hc) g.2.2) (X ∘ liftIndex (hn.trans_le ha) g.1)
        let h := height (encode A B C)
        let M := (padSize n h)^10 * 2^(h+3)
        SignedTrial code slope T hn A B C ∧ 0 < M ∧
        ∃ good : List ℕ, good.Nodup ∧ 11*M ≤ 16*good.length ∧
        ∀ r ∈ good, r < M ∧ ∃ p,
          attempt code slope T X Y Z D (hn.trans_le ha) (hn.trans_le hb) (hn.trans_le hc) hn g r =
            some p ∧ ∀ q, score X Y Z p ≤ score X Y Z q := by
  obtain ⟨code, slope, T, hT, sol⟩ := forWeightEleven h19
  have hd : Decides code slope T := fun p _ => sol p
  refine ⟨code, slope, T, hT, ?_⟩
  intro a b c d n X Y Z D hD hx hy hz hn ha hb hc
  have p : TripleIndex a b c := (⟨0, hn.trans_le ha⟩, ⟨0, hn.trans_le hb⟩, ⟨0, hn.trans_le hc⟩)
  obtain ⟨q, _, minq⟩ := Finset.exists_min_image Finset.univ (score X Y Z) ⟨p, Finset.mem_univ _⟩
  obtain ⟨g, cert, count, ok⟩ := optimal_block hd hD hx hy hz (hn.trans_le ha)
    (hn.trans_le hb) (hn.trans_le hc) hn q (fun z => minq z (Finset.mem_univ z))
  refine ⟨cost_blocks hn ha hb hc, g, ?_⟩
  intro A B C h M
  have pos : 0 < padSize n h := hn.trans_le (padSize_spec n h).1
  let win := success hn A B C code slope T
  refine ⟨cert, by unfold M; positivity, (List.range M).filter win,
    List.nodup_range.filter _, ?_, ?_⟩
  · rw [← List.countP_eq_length_filter]
    exact count
  · intro r hr
    obtain ⟨lt, pass⟩ := List.mem_filter.mp hr
    obtain ⟨w, hw, best⟩ := ok r pass
    refine ⟨List.mem_range.mp lt, _, ?_, best⟩
    exact congrArg (Option.map _) hw

end CVP.Checks.AVW.Vectors
