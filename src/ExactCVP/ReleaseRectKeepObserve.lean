import ExactCVP.ReleaseRectKeepAccess

/-! # Observing the return through caller-visible words alone -/
namespace CVPRelease.RectKeep

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RectSetup (Bank Raw Space Ports Payload rowWidth coeffWidth)
open RecoverRows (Answer)
open CVPRelease.Flow
open CVP.Parameters (Schedule Fits)
open CVP.Parameters renaming block → exponent

open Spec (Coeff Basis)
open Twice (Pair keepRows prepare pairsLaw)
open scoped ENNReal

variable {p : Bank} {n a b c d q : ℕ} {m u : Memory} {W : Window}
  {C : Twice.Cleared d n} {D : RecoverRows.Arrays n a b q}
  {R : Twice.Tables n a b c} {h : Spec.Coeff n} {H Z : Program} {s t : State}
variable {T : ℕ → ℕ} {plan : Schedule} {K : ℕ} {ρ δ : ℝ}
  {μ ν : PMF (Exit (Answer a b c n))} {x y : Exit (Answer a b c n)}

variable {z : State} {v : Answer a b c n}

/-- The answer address need not be known by the observer. -/
def read (n : ℕ) (m : Memory) : Coeff n := Edge.rowView m (m 214).toNat n

def observe (n : ℕ) (m : Memory) : (ℕ × ℕ × ℕ) × Coeff n :=
  (((m 211).toNat, (m 212).toNat, (m 213).toNat), read n m)

theorem Result.read_eq (r : Result Z p C D R h s v z) : read n z.mem = v.2 :=
  funext r.candidate.stored

theorem Result.observed (r : Result Z p C D R h s v z) :
    observe n z.mem = (Rectangle.indices v.1, v.2) := by
  simp only [observe, r.selected.1, r.selected.2.1, r.selected.2.2, Int.toNat_natCast,
    Rectangle.indices, r.read_eq]

/-- The restored caller sees the same triple and coefficient row that
the guest returned. An all-failure guest still supplies a candidate. -/
theorem Result.fallback (r : Result Z p C D R h s v z) (off : z.mem 210 = 0) :
    observe n z.mem = ((0,0,0), R.decode h (Incumbent.fallback (R.input C h))) ∧
      Candidate n (coeffWidth D R h + 2) (R.decode h (Incumbent.fallback (R.input C h))) z.mem := by
  have which := (r.flag.resolve_right (by omega)).2
  rw [r.observed, r.value, which]
  exact ⟨rfl, by rw [← which, ← r.value]; exact r.candidate⟩

theorem Complete.observed (e : Complete H Z T plan K p C D R h s ν) :
    ν.map (fun y => observe n y.state.mem) =
      (((R.input C h).search (Nat.two_pow_pos (exponent n))).law Z T).map
        (fun i => (Rectangle.indices i, R.decode h i)) := by
  let f := fun v : Answer a b c n => (Rectangle.indices v.1, v.2)
  have eq := congrArg (fun μ => PMF.map f μ) e.joint
  simp only [law, PMF.map_comp] at eq
  exact (Repeat.map_on fun y hy => (e.result y hy).observed).trans eq

theorem Complete.coefficients (e : Complete H Z T plan K p C D R h s ν) :
    Segment H s (ticks plan K p n a b c d (rowWidth C R h) s.pc Z.length)
      (ν.map (fun y => Exit.mk (read n y.state.mem) y.state y.ticks)) := by
  have eq : ν.map (fun y => Exit.mk (read n y.state.mem) y.state y.ticks) =
      ν.map (fun y => Exit.mk y.value.2 y.state y.ticks) :=
    Repeat.map_on fun y hy => by rw [(e.result y hy).read_eq]
  rw [eq]
  exact e.physical.map Prod.snd

variable {A : Basis d n} {u₀ u₁ u₂ : Fin d → ℚ}

theorem Complete.words (e : Complete H Z T plan K p (prepare A u₀ u₁ u₂) D R h s ν) :
    ν.map (fun y => read n y.state.mem) =
      R.law h A u₀ u₁ u₂ (Nat.two_pow_pos (exponent n)) Z T := by
  have eq := congrArg (fun μ => PMF.map Prod.snd μ) e.joint
  simp only [law, PMF.map_comp] at eq
  exact (Repeat.map_on fun y hy => (e.result y hy).read_eq).trans eq

/-- The extra geometric hypotheses are needed only to interpret the
unconditional coefficient law as a nearestness guarantee. -/
theorem Complete.success (e : Complete H Z T plan K p (prepare A u₀ u₁ u₂) D R h s ν)
    (calls : Signed.Calls Z T) (loc : Twice.Placement u₀ u₁ u₂)
    (compat : R.Compatible) (hit : R.Represents h A u₀) :
    (2 : ℝ≥0∞) / 3 ≤ ν.toOuterMeasure {y | Spec.Nearest A u₀ (read n y.state.mem)} := by
  have prob := R.success h A (Nat.two_pow_pos (exponent n)) calls loc compat hit
  rw [← e.words, PMF.toOuterMeasure_map_apply] at prob
  exact prob

/-- The two independent representative sets retain their true lengths. -/
theorem execute_pairs (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (A : Basis d n) (u₀ u₁ u₂ : Fin d → ℚ) (h : Coeff n)
    (ps : List (Pair n)) (ys : List (Coeff n)) (hp : 0 < ps.length) (hy : 0 < ys.length)
    (live : s.halted = false) (well : WellFormed s)
    (site : Guest.Placed H s.pc (program s.pc Z)) :
    let C := prepare A u₀ u₁ u₂
    let R := RectSetup.rectangle C h ps ys hp hy
    ∀ {D : RecoverRows.Arrays n (keepRows (C.midRow h) ps).length (keepRows C.diffRow ps).length q},
      Raw p C D R h s.mem →
      ∃ ν, Complete H Z T plan K p C D R h s ν ∧
        ν.map (fun y => some (read n y.state.mem)) =
          pairsLaw A h u₀ u₁ u₂ (Nat.two_pow_pos (exponent n)) ps ys Z T := by
  intro C R D raw
  obtain ⟨ν, e⟩ := execute fit calls rate raw live well site
  have eq := congrArg (fun μ => PMF.map some μ) e.words
  rw [PMF.map_comp] at eq
  rw [RecoverRows.pairs_law ps ys (RecoverRows.keep_pos (C.midRow h) hp)
    (RecoverRows.keep_pos C.diffRow hp) hy]
  exact ⟨ν, e, eq⟩

#print axioms Result.fallback
#print axioms Complete.observed
#print axioms Complete.coefficients
#print axioms Complete.words
#print axioms Complete.success
#print axioms execute_pairs

end CVPRelease.RectKeep

