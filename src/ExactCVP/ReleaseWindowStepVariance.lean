import ExactCVP.ReleaseWindowStepSearch

/-! # Unreduced arithmetic for the next variance -/

namespace CVPRelease.WindowStep

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Random (bits_mul_le)
open CVPBase
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized diagonals predecessors denominator)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction Represents Arrays pivots power fourth scaled)
open ExpLoop (Exact)

variable {m n h a i H : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window}

/-- Denominator for the first surviving squared length divided by 16 n².
The predecessor alone only removes the integral Gram pivot scale. -/
def divisor (b : Fraction) (D : ℤ) (n : ℕ) :=
  b.den * D * D * (16 * (n : ℤ) * n)

/-- Compare on a common denominator and keep it for the next invocation. -/
def successor (p b : Fraction) (D : ℤ) (n i : ℕ) : Fraction :=
  let w := PickScan.upper (positivePair p) n i
  let d := divisor b D n
  ⟨max (w.num * d) (b.num * w.den), w.den * d⟩

theorem common_max {w b : Fraction} {x y : ℚ} (hx : Represents w x) (hy : Represents b y) :
    Represents ⟨max (w.num*b.den) (b.num*w.den), w.den*b.den⟩ (max x y) := by
  refine ⟨le_max_of_le_left (mul_nonneg hx.num hy.den.le), mul_pos hx.den hy.den, ?_⟩
  dsimp only
  rw [Int.cast_max, Int.cast_mul, Int.cast_mul, Int.cast_mul, ← hx.exactValue, ← hy.exactValue]
  have flip : (w.num : ℚ) / w.den ≤ b.num / b.den ↔
      (w.num : ℚ)*b.den ≤ b.num*w.den :=
    div_le_div_iff₀ (Int.cast_pos.mpr hx.den) (Int.cast_pos.mpr hy.den)
  rcases le_total ((w.num : ℚ) / w.den) (b.num / (b.den : ℚ)) with le | le
  · rw [max_eq_right le, max_eq_right (flip.mp le), mul_comm (w.den : ℚ),
      mul_div_mul_right _ _ (Int.cast_pos.mpr hx.den).ne']
  · have cross := (div_le_div_iff₀ (Int.cast_pos.mpr hy.den) (Int.cast_pos.mpr hx.den)).mp le
    rw [max_eq_left le, max_eq_left cross, mul_div_mul_right _ _ (Int.cast_pos.mpr hy.den).ne']

theorem successor_spec {b : Fraction} {g : ℚ}
    (hn : 0 < n) (pos : 0 < D) (hs : 0 < s) (val : (p.num : ℚ) / p.den = s)
    (hg : Represents b (g * (D : ℚ)^2)) (diag : 0 < b.num) (i : ℕ) :
    let q := successor p b D n i
    Represents q (Pick.nextVariance s g n i) ∧ 0 < q.num ∧ 0 < Pick.nextVariance s g n i := by
  have gpos : 0 ≤ g := nonneg_of_mul_nonneg_left hg.nonneg (by positivity)
  have bpos := hg.den
  have dpos : 0 < divisor b D n := by unfold divisor; positivity
  have second : Represents ⟨b.num, divisor b D n⟩ (g / (16 * (n : ℚ)^2)) := by
    refine ⟨diag.le, dpos, ?_⟩
    dsimp only [divisor]
    push_cast
    rw [← div_div, mul_assoc (b.den : ℚ), ← pow_two, ← div_div (b.num : ℚ) (b.den : ℚ),
      hg.exactValue, mul_div_cancel_right₀ _ (by positivity : (D : ℚ)^2 ≠ 0), mul_assoc, ← pow_two]
  have w := (positivePair_spec hs val).1.upper n i
  intro q
  rw [Pick.nextVariance_eq hn gpos]
  have eq : Represents q (max (Pick.wSq s n i) (g / (16 * (n : ℚ)^2))) :=
    common_max w second
  have qpos : 0 < q.num := lt_of_lt_of_le (mul_pos diag w.den) (le_max_right ..)
  exact ⟨eq, qpos, eq.exactValue ▸ div_pos (Int.cast_pos.mpr qpos) (Int.cast_pos.mpr eq.den)⟩

/-- A successful handoff returns an actual strictly positive pair at 56–57.
On exhaustion these two cells are ignored. -/
structure Result {k : ℕ} (xs : Fin k → ℚ) (s : ℚ) (n : ℕ) (u : Memory) : Prop where
  stop : u 55 = if cut xs s n < k then 0 else 1
  none : Pick.afterCut xs s n (Pick.choose xs s n) (cut xs s n) = none ↔ u 55 = 1
  some : ∀ ht : cut xs s n < k,
    let v := Pick.nextVariance s (xs ⟨cut xs s n, ht⟩) n (Pick.choose xs s n)
    Pick.afterCut xs s n (Pick.choose xs s n) (cut xs s n) = some v ∧
    0 < v ∧ 0 < u 56 ∧ 0 < u 57 ∧ (u 56 : ℚ) / u 57 = v

theorem proper_result (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (hn : 0 < n)
    (hs : 0 < s) (val : (p.num : ℚ) / p.den = s)
    (ht : cut (Pick.suffixData (gsLengthSq A) h) s n < n-h)
    (flag : u 55 = 0)
    (pair : let xs := Pick.suffixData (gsLengthSq A) h
            let j : Fin (n-h) := ⟨cut xs s n, ht⟩
            let q := successor p (pivots (cache D X y) h j) D n (Pick.choose xs s n)
            u 56 = q.num ∧ u 57 = q.den) :
    Result (Pick.suffixData (gsLengthSq A) h) s n u := by
  let xs := Pick.suffixData (gsLengthSq A) h
  let j : Fin (n-h) := ⟨cut xs s n, ht⟩
  obtain ⟨b, pos⟩ := pivot rep full h j
  obtain ⟨eq, pn, pv⟩ := successor_spec hn rep.pos hs val b pos (Pick.choose xs s n)
  refine ⟨by rw [flag, ite_eq_left ht], ?_, fun hit => ?_⟩
  · rw [Pick.afterCut_none_iff, flag]
    omega
  · rw [pair.1, pair.2]
    exact ⟨Pick.afterCut_some _ _ _ _ hit, pv, pn, eq.den, eq.exactValue⟩

theorem full_result {k : ℕ} {xs : Fin k → ℚ} (endCut : cut xs s n = k)
    (flag : u 55 = 1) : Result xs s n u := by
  refine ⟨by simp [flag, endCut], ?_, fun ht => by omega⟩
  rw [Pick.afterCut_none_iff, flag, endCut]
  simp

#print axioms successor
#print axioms successor_spec
#print axioms proper_result

end CVPRelease.WindowStep
