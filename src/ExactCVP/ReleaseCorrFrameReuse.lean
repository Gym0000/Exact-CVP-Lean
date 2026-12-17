import ExactCVP.ReleaseCorrFrameRun

/-!
# Using the frame in a larger placed program

A writer between two calls keeps its own declared write set. In particular
a buffer below the arena only needs protection from the writer itself.
-/

namespace CVPRelease.CorrFrame

open LinftySVP.Algorithm (State Program run space)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered.Main (Window Text lowered ctl)
open LinftySVP.Layered.Main.Impl.Kit (Span)
open RSA.RAM.Lib (WordsAt PtrsAt PrefixIn)
open RSA.RAM.Lib.Compose (Runs writePrefix_mono writePrefix_append)
open CVPBase.Distance.Rows (Layout)
open CVP.FixedMoves (walk)
open Correction (count caller Replaced Ready timeBound addressLength)

variable {m n base cp up cap k D g v A : ℕ} {l : Layout}
    {B : Matrix (Fin m) (Fin n) ℚ} {t t' : Fin m → ℚ} {c c' : Fin n → ℤ}
    {us : List (Fin n → ℤ)} {P : Program} {s z : State}

namespace Framed

variable (r : Framed P s B t c us l base cp up cap k z D g v A)
include r

theorem words {p j : ℕ} {xs : List ℤ} {y : State}
    (data : WordsAt s.mem p xs) (low : 30 ≤ p) (high : p+xs.length ≤ base)
    (le : j ≤ k) (hy : y ∈ (run P j s).support) : WordsAt y.mem p xs :=
  fun i => (r.gap le hy (p+i.val) (by omega) (by omega)).trans (data i)

/-- The usual 56 library pointer slots at addresses 200 through 255
are protected at every clock of any call with a high arena. -/
theorem headers {ps : List ℕ} {j : ℕ} {y : State}
    (data : PtrsAt s.mem ps) (len : ps.length ≤ 56) (high : 258 ≤ base)
    (le : j ≤ k) (hy : y ∈ (run P j s).support) : PtrsAt y.mem ps :=
  fun i => (r.gap le hy (200+i.val) (by omega) (by omega)).trans (data i)

/-- Reuse without any intervening initialization, including on exhaustion. -/
theorem again (room : base+count us+9 < l.coeff) (next : At P z.pc (caller z.pc)) :
    ∃ j y, Call P z B t (walk B t us c cap) us l base cp up cap j y ∧
      run P (k+j) s = PMF.pure y ∧
      WritePrefix P s (k+j) (footprint base (count us) n l.coeff cp) ∧
      y.pc = s.pc+264 ∧ y.mem 28 = ↑cap := by
  obtain ⟨j, y, call⟩ := run_caller next r.live r.next room r.permanent
  exact ⟨j, y, call, (r.resume _).trans call.law,
    writePrefix_append r.law r.writePrefix call.writePrefix, by rw [call.pc, r.pc],
    call.permanent⟩

/-- Compose two real caller executions with a placed library writer.
The only added footprint is the writer's own set. The joint prefix
covers the writer too, and the clock includes its actual span. -/
theorem then_call {w : Window} {text : Text} {ticks : ℕ} {E : Finset ℕ}
    (room : base+count us+9 < l.coeff)
    (place : At P z.pc (fragment ctl (lowered text) z.pc))
    (writer : Runs w text z.mem ticks E (Replaced B t' c' us l base cp up z.mem))
    (protect : 28 ∉ E)
    (next : At P (z.pc+(lowered text).size) (caller (z.pc+(lowered text).size))) :
    ∃ j x d y, j ≤ ticks ∧
      Span w (z.pc+(lowered text).size) P z x j ∧ PrefixIn text z.mem j E ∧
      SameOutside E z.mem x.mem ∧ Ready B t' c' us l base cp up x.mem ∧
      Call P x B t' c' us l base cp up cap d y ∧
      run P (k+j+d) s = PMF.pure y ∧
      WritePrefix P s (k+j+d) (footprint base (count us) n l.coeff cp ∪ E) ∧
      SameOutside (footprint base (count us) n l.coeff cp ∪ E) s.mem y.mem ∧
      (∀ p ≤ k+j+d, ∀ b ∈ (run P p s).support, ∀ i, 30 ≤ i → i < base → i ∉ E →
        b.mem i = s.mem i) ∧
      y.pc = z.pc+(lowered text).size+132 ∧
      y.time ≤ s.time + timeBound m n (count us) cap g v A +
        w.unit (z.pc+(lowered text).size) * j +
        timeBound m n (count us) cap (Spec.cvpBits B t').length (CVP.ResidentPack.coeffWidth c' us)
          (addressLength x.pc m n (count us) l cp up) ∧
      y.peak ≤ max s.peak (space s.mem) + 2*(y.time-s.time) := by
  obtain ⟨u, j, steps, len, value, frame, pre⟩ := writer
  obtain ⟨x, data, pc, live, hosts⟩ := steps z rfl
  have span := hosts P r.live place _ le_rfl
  rw [← data] at frame value
  have ready := r.next.replace value
  have reg := (frame 28 protect).trans r.permanent
  rw [← pc] at next
  obtain ⟨d, y, call⟩ := run_caller next (live r.live) ready room reg
  have first := (r.resume j).trans span.run
  have law := (Input.continue_run first d).trans call.law
  have wr : WritePrefix P s (k+j+d) (footprint base (count us) n l.coeff cp ∪ E) :=
    writePrefix_append first (writePrefix_append r.law
      (writePrefix_mono r.writePrefix Finset.subset_union_left)
      (writePrefix_mono (pre P z rfl r.live place) Finset.subset_union_right))
      (writePrefix_mono call.writePrefix Finset.subset_union_left)
  refine ⟨j, x, d, y, len, span, pre, frame, ready, call, law, wr,
    wr.frame _ le_rfl y (by rw [law]; simp), ?_, by rw [call.pc, pc], ?_, ?_⟩
  · intro p hp b hb i lo hi away
    exact wr.frame p hp b hb i (fun hit => (Finset.mem_union.mp hit).elim
      (gap_outside r.next lo hi) away)
  · exact call.time.trans (Nat.add_le_add_right
      (span.time.trans (Nat.add_le_add_right r.time _)) _)
  · have rest : run P (j+d) z = PMF.pure y := (Input.continue_run span.run d).trans call.law
    have supp : y ∈ (run P (j+d) z).support := by rw [rest]; simp
    have pay := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed P _ z y r.well supp
    have mono := (FasterSVP.RAM.run_mono P _ z y supp).1
    have init := (FasterSVP.RAM.run_mono P k s z (by rw [r.law]; simp : z ∈ (run P k s).support)).1
    have := r.peak
    omega

end Framed
end CVPRelease.CorrFrame

#print axioms CVPRelease.CorrFrame.Framed.words
#print axioms CVPRelease.CorrFrame.Framed.headers
#print axioms CVPRelease.CorrFrame.Framed.again
#print axioms CVPRelease.CorrFrame.Framed.then_call
