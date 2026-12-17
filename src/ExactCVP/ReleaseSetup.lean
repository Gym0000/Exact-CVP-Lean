import ExactCVP.ReleaseSamplingABI
import ExactCVP.ReleaseSetupRun

/-!
# Physical shifted-sampler header setup

`text` is a fixed, coin-free fragment of 82 instructions. Use `setup_run`
with a caller's window, or `runs` with the explicit window below. Both
have exactly `SamplingABI.Header` as their postcondition. The tape-start
word is arbitrary. `placed_run` specializes the certificate to any live
entry in an enclosing program and exposes the charged execution.
-/

namespace CVPRelease.Setup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open ScalarBounds (ratBits inputBits)

/-- This window is for charging only. There is no packet or heap precondition. -/
def setupWindow (w p : ℕ) : Window := ⟨258, 259, wordBound w p, by decide⟩

variable {m : Memory} {q c : ℚ} {w p : ℕ}

/-- End-to-end library contract with no auxiliary input values. -/
theorem runs (hq : 0 < q) (hp : 1 ≤ p) (hw : ratBits q ≤ w) (hc : ratBits c ≤ w)
    (input : SamplingABI.Input m q c p) :
    Runs (setupWindow w p) text m (tickBound w p) writes (fun u => SamplingABI.Header u q c p) :=
  setup_run (show 256 < 259 by decide) (le_refl (wordBound w p)) hq hp hw hc input

/-- The common width can also be inferred from the two rational inputs. -/
theorem intrinsic_run (hq : 0 < q) (hp : 1 ≤ p) (input : SamplingABI.Input m q c p) :
    Runs (setupWindow (inputBits q c) p) text m (tickBound (inputBits q c) p) writes
      (fun u => SamplingABI.Header u q c p) :=
  runs hq hp (le_max_left _ _) (le_max_right _ _) input

/-- The same memory and actual return tick work in every caller. -/
theorem certificate (hq : 0 < q) (hp : 1 ≤ p) (hw : ratBits q ≤ w) (hc : ratBits c ≤ w)
    (input : SamplingABI.Input m q c p) :
    ∃ u k, Steps (setupWindow w p) text m u k ∧ k ≤ tickBound w p ∧
      SamplingABI.Header u q c p ∧ SameOutside writes m u ∧ PrefixIn text m k writes ∧
      u 225 = m 225 ∧ (∀ i, 240 ≤ i → i ≤ 255 → u i = m i) ∧
      (∀ i, 230 ≤ i → i ≤ 236 → bits (u i) ≤ wordBound w p) := by
  obtain ⟨u, k, path, bound, header, fr, pre⟩ := runs hq hp hw hc input
  exact ⟨u, k, path, bound, header, fr, pre, (preserved fr).2.1,
    (preserved fr).2.2.1, header_bits hq hw hc hp header⟩

/-- Physical bit time includes the size of the relocated jump targets. -/
def timeBound (w p pc : ℕ) : ℕ :=
  (setupWindow w p).unit (pc + 82) * tickBound w p

theorem timeBound_eq (w p pc : ℕ) :
    timeBound w p pc =
      let a := (max 259 (pc + 82)).size
      (1 + 3 * a + (w + 6 * p + 80 + a + 3) ^ 2) * (20 * w + 21 * p + 318) := rfl

/-- At any placement, the actual deterministic prefix returns to the next
instruction and preserves every non-target cell at *every* intermediate
clock. No part of the caller's continuation is charged as setup. -/
theorem placed_run {P : Program} {s : State} (hq : 0 < q) (hp : 1 ≤ p)
    (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) (input : SamplingABI.Input s.mem q c p)
    (live : s.halted = false) (atEntry : At P s.pc (fragment ctl (lowered text) s.pc)) :
    ∃ k z, k ≤ tickBound w p ∧ run P k s = PMF.pure z ∧ z.pc = s.pc + 82 ∧
      z.halted = false ∧ SamplingABI.Header z.mem q c p ∧ SameOutside writes s.mem z.mem ∧
      WritePrefix P s k writes ∧
      (∀ j ≤ k, ∀ v ∈ (run P j s).support, SameOutside writes s.mem v.mem) ∧
      LinkedBounds.PrefixBounds P s k 259 (wordBound w p + (max 259 (s.pc + 82)).size + 2) ∧
      z.time ≤ s.time + timeBound w p s.pc := by
  obtain ⟨u, k, path, bound, header, fr, pre⟩ := runs hq hp hw hc input
  obtain ⟨z, mem, pc, running, exec⟩ := path s rfl
  have span := exec P live atEntry (s.pc + 82) (by rw [text_size])
  have wp := pre P s rfl live atEntry
  rw [text_size] at pc
  subst u
  exact ⟨k, z, bound, span.run, pc, running live, header, fr, wp, wp.frame, span.prefix,
    span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _)⟩

end CVPRelease.Setup
