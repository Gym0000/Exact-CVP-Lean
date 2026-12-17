import ExactCVP.ReleaseRecoverRowsLaw

/-! # Original-basis coefficients from the physical return words

Both statements are equalities of distributions. They do not require a
common digit label, target placement, or the existence of a nearest witness.
-/
namespace CVPRelease.RecoverRows

open Spec (Coeff)
open CVP.Checks.AVW.Vectors (TripleIndex)
open CVPRelease.Flow
open FullTile (Locations)
open LinftySVP.Algorithm (Program State Memory WellFormed run)
open RSA.RAM.Lib (rg)
open RSA.RAM.Lib.Compose (mem_rg)

variable {a b c n q d w v B N K : ℕ} {R : Twice.Tables n a b c} {h : Coeff n}
  {p : TripleIndex a b c} {D : Arrays n a b q} {L : Bases} {l : Locations}
  {C : Twice.Cleared d n} {s : State} {H Z : Program} {T : ℕ → ℕ}
  {x : Exit (TripleIndex a b c)}
open CVP.Parameters (Schedule block Fits)
variable {plan : Schedule} {ρ δ : ℝ}
variable {A : Spec.Basis d n} {t t₁ t₂ : Fin d → ℚ} {ν : PMF (Exit (Answer a b c n))}

/-- Forgetting the triple retains the charged segment on the same states. -/
theorem Complete.coefficients (e : Complete H Z T plan K l v B C L w D R h s ν) :
    Segment H s (totalTicks plan K v n d B s.pc Z.length a b c)
      (ν.map (fun y => Exit.mk y.value.2 y.state y.ticks)) :=
  e.physical.map Prod.snd

theorem Complete.labels (e : Complete H Z T plan K l v B (Twice.prepare A t t₁ t₂) L w D R h s ν) :
    ν.map (fun y => y.value.2) = R.law h A t t₁ t₂ (Nat.two_pow_pos (block n)) Z T := by
  have eq := congrArg (fun μ => PMF.map Prod.snd μ) e.law
  simp only [PMF.map_comp] at eq
  exact eq

theorem Complete.words (e : Complete H Z T plan K l v B (Twice.prepare A t t₁ t₂) L w D R h s ν) :
    ν.map (fun y => read L n y.state.mem) = R.law h A t t₁ t₂ (Nat.two_pow_pos (block n)) Z T := by
  rw [← e.labels]
  exact Repeat.map_on (fun y hy => congrArg Prod.snd (e.stored y hy))

/-- Charged execution at any placement. The joint observation is of
three physical index words and the entire signed destination array. -/
theorem execute (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (init : Start l v B (Twice.prepare A t t₁ t₂) L w D R h s)
    (here : Guest.Placed H s.pc (program s.pc Z)) :
    ∃ ν, Complete H Z T plan K l v B (Twice.prepare A t t₁ t₂) L w D R h s ν ∧
      ν.map (fun y => observe L n y.state.mem) =
        ((R.search h A t t₁ t₂ (Nat.two_pow_pos (block n))).law Z T).map
          (fun p => (Rectangle.indices p,R.decode h p)) ∧
      ν.map (fun y => read L n y.state.mem) =
        R.law h A t t₁ t₂ (Nat.two_pow_pos (block n)) Z T := by
  obtain ⟨ν,e⟩ := execute_cleared fit calls rate init here
  exact ⟨ν,e,e.observed,e.words⟩

open Twice (Pair keepRows prepare pairsLaw)

/-- The source lists need only be nonempty. The two deduplications use
different maps, including when the numbers of kept representatives agree. -/
theorem keep_pos {α : Type} (f : α → Fin d → ℤ) {ps : List α} (hp : 0 < ps.length) :
    0 < (keepRows f ps).length :=
  Twice.keepRows_pos f (List.get_mem ps ⟨0,hp⟩)

theorem pairs_law (ps : List (Pair n)) (ys : List (Coeff n))
    (hu : 0 < (keepRows ((prepare A t t₁ t₂).midRow h) ps).length)
    (hv : 0 < (keepRows (prepare A t t₁ t₂).diffRow ps).length)
    (hw : 0 < ys.length) :
    pairsLaw A h t t₁ t₂ (Nat.two_pow_pos (block n)) ps ys Z T =
      (((prepare A t t₁ t₂).rectangle h ps ys hu hv hw).law h A t t₁ t₂
        (Nat.two_pow_pos (block n)) Z T).map some := by
  unfold Twice.pairsLaw Twice.runPairsWith
  dsimp only
  rw [dite_eq_left hu,dite_eq_left hv,dite_eq_left hw,Twice.Tables.runWith_law]
  rfl

theorem execute_pairs (fit : Fits plan ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ P : ℕ, 2 ≤ P → (T P : ℝ) ≤ K * (P : ℝ) ^ (3 - δ))
    (A : Spec.Basis d n) (t t₁ t₂ : Fin d → ℚ) (h : Coeff n)
    (ps : List (Pair n)) (ys : List (Coeff n)) (hp : 0 < ps.length) (hy : 0 < ys.length)
    (here : Guest.Placed H s.pc (program s.pc Z)) :
    let C := prepare A t t₁ t₂
    let R := C.rectangle h ps ys (keep_pos (C.midRow h) hp) (keep_pos C.diffRow hp) hy
    ∀ {D : Arrays n (keepRows (C.midRow h) ps).length (keepRows C.diffRow ps).length q},
      Start l v B C L w D R h s →
      ∃ ν, Complete H Z T plan K l v B C L w D R h s ν ∧
        ν.map (fun y => some (read L n y.state.mem)) =
          pairsLaw A h t t₁ t₂ (Nat.two_pow_pos (block n)) ps ys Z T := by
  intro C R D init
  obtain ⟨ν,e,_,eq⟩ := execute fit calls rate init here
  refine ⟨ν,e,?_⟩
  rw [pairs_law ps ys (keep_pos (C.midRow h) hp) (keep_pos C.diffRow hp) hy,← eq,PMF.map_comp]
  rfl

#print axioms Complete.coefficients
#print axioms Complete.words
#print axioms execute
#print axioms pairs_law
#print axioms execute_pairs

end CVPRelease.RecoverRows
