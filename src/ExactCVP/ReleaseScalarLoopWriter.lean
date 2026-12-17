import ExactCVP.ReleaseScalarLoopPlaced

/-!
# Linking the variable-duration call after a separate writer

The conditional writer interface is only used in this file. A caller
running for a common amount of fuel across all tapes must give its
continuation the actual remaining fuel on each path. The scalar law
is stated at the live return, before that continuation can modify 244.
-/

namespace CVPRelease.ScalarLoop

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open ScalarBounds (ratBits attempts)
open GDD.Sampling

variable {W : Window} {q c : ℚ} {w p src before : ℕ} {P : Program} {s : State}

/-- State supplied by a preceding tape writer, including its actual PC,
clock, peak, scratch contents and tags. -/
structure Entry (P : Program) (src : ℕ) (x : Scalar.Tape (tapeSize q c p)) (s : State) : Prop where
  input : Input s.mem q c p
  base : s.mem 225 = (src : ℤ)
  tags : Pilot.B.Tagged s.mem src (List.ofFn x)
  live : s.halted = false
  code : At P s.pc (fragment ctl (lowered text) s.pc)

theorem reindex_uniform {m n : ℕ} (eq : m = n) :
    (Draw.fairBits m).map (Scalar.reindex eq) = Draw.uniform (Scalar.Tape n) := by
  subst n
  rw [Draw.fairBits_uniform]
  exact PMF.map_id _

/-- The return marginal includes all failure paths, without conditioning
on the status bit. -/
theorem return_law (hq : 0 < q) {ret : Scalar.Tape (tapeSize q c p) → State}
    (res : ∀ x, Result hq src x (ret x).mem) :
    let μ := (Draw.fairBits (tapeSize q c p)).map (fun x => (ret x).mem 244)
    μ = scalarSampler (.shifted c) q (1 / 2 ^ p) (h p) (IntegerSampler.ticket q c (h p)) ∧
    GDD.Prob.tvDist μ (scalarPMF (Real.sqrt_pos.mpr (by exact_mod_cast hq : (0:ℝ) < q))
      (c : ℝ)) ≤ ((1 / 2 ^ p : ℚ) : ℝ) := by
  have eq : (fun x => (ret x).mem 244) =
      IntegerSampler.program q c (1 / 2 ^ p) ∘ Scalar.reindex (tape_eq hq c p) :=
    funext fun x => (res x).scalar
  dsimp only
  rw [eq, ← PMF.map_comp, reindex_uniform]
  have law := IntegerSampler.release hq (ScalarBounds.dyadic_pos p) c
  refine ⟨?_, law.2.2⟩
  have same : scalarBudgetCoinBits (1 / 2 ^ p) = h p := ScalarBounds.scalarBudgetCoinBits_eq p
  simpa only [same] using law.1

/-- The writer and the caller share the same physical program and state.
The first conjunct gives charged return states for every tape. The last
one is an equality of physical execution laws for every sufficient fuel. -/
theorem after_writer {writer : Scalar.Tape (tapeSize q c p) → State}
    (b : Bounds W q c w p src) (law : run P before s = (Draw.fairBits (tapeSize q c p)).map writer)
    (ready : ∀ x, Entry P src x (writer x)) :
    ∃ (ret : Scalar.Tape (tapeSize q c p) → State) (n : Scalar.Tape (tapeSize q c p) → ℕ),
      (∀ x, Execution W P.length P (writer x) (ret x) b.positive w src x (n x)) ∧
      ((Draw.fairBits (tapeSize q c p)).map (fun x => (ret x).mem 244) =
        scalarSampler (.shifted c) q (1 / 2 ^ p) (h p) (IntegerSampler.ticket q c (h p))) ∧
      (∀ fuel, ticks q c w p ≤ fuel → run P (before + fuel) s =
        (Draw.fairBits (tapeSize q c p)).bind fun x => run P (fuel - n x) (ret x)) := by
  choose ret n exec using fun x => execution_of_width b.positive b.precision b.qbits b.cbits
    (ready x).input (ready x).base b.high (ready x).tags b.end_le b.wide
    (ready x).live (ready x).code
  refine ⟨ret, n, exec, (return_law b.positive (ret := ret) (src := src)
    (fun x => (exec x).result)).1, ?_⟩
  intro fuel enough
  rw [run_add, law, PMF.bind_map]
  apply congrArg (PMF.bind (Draw.fairBits (tapeSize q c p)))
  funext x
  have join := (exec x).continue_run (fuel - n x)
  rw [Nat.add_sub_of_le ((exec x).account.cap.trans enough)] at join
  exact join

end CVPRelease.ScalarLoop
