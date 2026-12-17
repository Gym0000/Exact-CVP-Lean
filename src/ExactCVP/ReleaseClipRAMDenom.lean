import ExactCVP.ReleaseClipRAMPrepared

/-! # Direct entry from the public denominator representation -/

namespace CVPRelease.ClipRAM

open LinftySVP.Algorithm (bits addressBits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun)

open Chunks (blockLog indirect)
open Edge (Observed Log loopLog)
open ScoreRAM (Traced)

variable {W : Window} {s y : Memory} {p q r m n u w : ℕ} {e : ℤ}
  {A : Spec.Basis m n} {X : IntTable m n} {z : Spec.Coeff n}
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.Structured (At fragment SameOutside)

variable {P : Program} {x b : State} {H L : ℕ}
variable {t : Fin m → ℚ}

noncomputable def preparedLog (p q r u : ℕ) (A : Spec.Basis m n) (t : Fin m → ℚ) (z : Spec.Coeff n) : Log :=
  [none,none] ++ (clipLog p q r u (Twice.prepare A t t 0).matrix z (Moves.inside A u z) ++
    [none,none])

theorem prepared_exact (lay : Layout W p q r m n)
    (tq : Disjoint (rg (p+m*n) m) (rg q m)) (tr : Disjoint (rg (p+m*n) m) (rg r n))
    (h : DenomRAM.Prepared A t p s) (args : ScoreRAM.Args p q r m n s)
    (arg : s 218 = (u : ℤ)) (row : RowAt s r z) (hz : Fits w z)
    (wide : width (preparedWidth A t w) m n u ≤ (W.env 0).width) :
    ∃ a, Traced W preparedText s a (2+(ticks m n u (Moves.inside A u z)+2))
      (preparedWrites q r m n) (preparedLog p q r u A t z) ∧
      DenomRAM.Prepared A t p a ∧ RowAt a r (Moves.clip A u z) := by
  obtain ⟨hx, he⟩ := prepared_bits h w
  have word : bits (Twice.inputDen A t : ℤ) ≤ (W.env 0).width := by unfold width at wide; omega
  obtain ⟨a, save, scale⟩ := save_exact lay.toLayout.room h.common word
  have := lay.xHigh
  have := lay.zHigh
  have input : Input p q r u (Twice.inputDen A t : ℤ) (Twice.prepare A t t 0).matrix z a := by
    refine ⟨⟨⟨(save.frame _ (by decide)).trans args.rows, (save.frame _ (by decide)).trans args.cols,
      (save.frame _ (by decide)).trans args.matrix, (save.frame _ (by decide)).trans args.target,
      (save.frame _ (by decide)).trans args.coeff⟩, scale, (save.frame _ (by decide)).trans arg⟩,
      fun i j => ?_, fun i => ?_⟩
    · exact (save.frame _ (by rw [Finset.mem_insert, Finset.mem_singleton]; omega)).trans
        (h.matrix t 0 i j)
    · exact (save.frame _ (by rw [Finset.mem_insert, Finset.mem_singleton]; omega)).trans (row i)
  obtain ⟨b, clip, out⟩ := clip_exact lay input (input_scaled A t) hx
    (fun i => (hz i).trans (le_max_right ..)) he wide
  obtain ⟨c, restore, den⟩ := return_exact lay.toLayout.room out.args.scale word
  have sub₁ : ({20,217} : Finset ℕ) ⊆ preparedWrites q r m n := by
    intro i hi
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [preparedWrites, Finset.mem_insert, mem_writes]
    omega
  have sub₂ : ({20,220} : Finset ℕ) ⊆ preparedWrites q r m n := by
    intro i hi
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [preparedWrites, Finset.mem_insert, mem_writes]
    omega
  have path := (save.enlarge sub₁).seq ((clip.enlarge (Finset.subset_insert ..)).seq
    (restore.enlarge sub₂))
  refine ⟨c, path, prepared_keep lay h tq tr path.frame den, fun i => ?_⟩
  exact (restore.frame _ (by rw [Finset.mem_insert, Finset.mem_singleton]; omega)).trans
    (out.output i)

theorem prepared_run (lay : Layout W p q r m n)
    (tq : Disjoint (rg (p+m*n) m) (rg q m)) (tr : Disjoint (rg (p+m*n) m) (rg r n))
    (h : DenomRAM.Prepared A t p s) (args : ScoreRAM.Args p q r m n s)
    (arg : s 218 = (u : ℤ)) (row : RowAt s r z) (hz : Fits w z)
    (wide : width (preparedWidth A t w) m n u ≤ (W.env 0).width) :
    Runs W preparedText s (2+(budget m n u+2)) (preparedWrites q r m n) (fun y =>
      DenomRAM.Prepared A t p y ∧ RowAt y r (Moves.clip A u z)) := by
  obtain ⟨_, path, out⟩ := prepared_exact lay tq tr h args arg row hz wide
  exact ⟨_, _, path.steps, Nat.add_le_add_left (Nat.add_le_add_right (ticks_le ..) _) _,
    out, path.frame, path.writes⟩

theorem prepared_placed (lay : Layout W p q r m n)
    (tq : Disjoint (rg (p+m*n) m) (rg q m)) (tr : Disjoint (rg (p+m*n) m) (rg r n))
    (h : DenomRAM.Prepared A t p x.mem) (args : ScoreRAM.Args p q r m n x.mem)
    (arg : x.mem 218 = (u : ℤ)) (row : RowAt x.mem r z) (hz : Fits w z)
    (wide : width (preparedWidth A t w) m n u ≤ (W.env 0).width)
    (live : x.halted = false) (here : At P x.pc (preparedProgram x.pc)) (limit : x.pc+77 ≤ L) :
    ∃ b, Returned W L P x b 77 (2+(ticks m n u (Moves.inside A u z)+2)) (2+(budget m n u+2))
      (preparedWrites q r m n) (preparedLog p q r u A t z) ∧
      DenomRAM.Prepared A t p b.mem ∧ RowAt b.mem r (Moves.clip A u z) := by
  obtain ⟨_, path, out⟩ := prepared_exact lay tq tr h args arg row hz wide
  exact returned (post := fun y => DenomRAM.Prepared A t p y ∧ RowAt y r (Moves.clip A u z))
    path out (Nat.add_le_add_left (Nat.add_le_add_right (ticks_le ..) _) _) live here limit

#print axioms prepared_run
#print axioms prepared_exact
#print axioms prepared_placed

end CVPRelease.ClipRAM
