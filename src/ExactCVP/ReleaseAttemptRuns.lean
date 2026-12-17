import ExactCVP.ReleaseAttemptCall

/-!
# Charged execution of one attempt

The index is tested before the Gaussian call. On an invalid index the
postcondition certifies a three-cell frame. For every valid index it
identifies the physical ratio and threshold even if the coin rejects.
-/

namespace CVPRelease.Attempt

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open RSA.Machine.Primitives
open ExpLoop (Exact)
open ScalarBounds (ratBits)

/-- The branch on the index precedes all use of the candidate in this count. -/
def steps (q c : ℚ) (p i u : ℕ) : ℕ :=
  if i < count q c p then 1 + (1 + validSteps q c p u (candidate q c p i)) else 5

theorem steps_le (q c : ℚ) {p : ℕ} (hp : 1 ≤ p) (i u : ℕ) : steps q c p i u ≤ ticks p := by
  unfold steps
  split
  · apply le_trans _ (budget_le hp)
    unfold validSteps callSteps
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.add_le_add (GaussRAM.steps_le ..) (finish_le ..)) _) _) _
  · unfold ticks
    omega

structure Result (m : Memory) (q c : ℚ) (p i u : ℕ) (z : Memory) : Prop where
  answer : Answer z (SamplingABI.test q c p i u)
  header : Header z q c p
  words : Words z i u
  control : z 256 = 1
  valid : i < count q c p → Evaluated q c p (candidate q c p i) z
  invalid : count q c p ≤ i → SameOutside invalidWrites m z

variable {W : Window} {m : Memory} {q c : ℚ} {w p i u : ℕ}

/-- A caller-supplied window and the exact physical count, with no
assumptions on any previous contents of the destination cells. -/
theorem exact_of_width (room : ctl < W.hi) (wide : width (w+p) ≤ (W.env 0).width)
    (a : Header m q c p) (r : Words m i u) (hq : 0 < q) (hp : 1 ≤ p)
    (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) (hi : i < 2^indexSize q c p) (hu : u < 2^h p) :
    Exact W text m (steps q c p i u) writes (Result m q c p i u) := by
  have s := ScalarBounds.shifted_bounds hq hw hc hp
  have g := gate_bits hq s hi wide
  rcases lt_or_ge i (count q c p) with valid | bad
  · rw [steps, ite_eq_left valid]
    apply (gate_exact room a r g).seq invalid_subset (Finset.Subset.refl _)
    intro v fr diff
    have on : 0 < v 20 := by rw [diff]; omega
    have word : bits (v 20) ≤ (W.env 0).width := by rw [diff]; exact g.guard
    have start := fr.mono invalid_subset
    obtain ⟨z, path, ⟨ev, ans⟩, frame, pre⟩ :=
      valid_exact room wide (header_frame a start) (words_frame r start) hq hp hw hc hu g
        (candidate_bounds hq s valid)
    have tr := (show Build.Trace W writes validText v z _ from ⟨path, frame, pre⟩).ifPos
      (r := r[20]) (b := rejectText) on room word
    have full := start.trans frame
    refine ⟨z, tr.steps, ⟨?_, header_frame a full, words_frame r full, ev.control, fun _ => ev,
      fun ge => (not_le.mpr valid ge).elim⟩, tr.frame, tr.writes⟩
    rw [SamplingABI.test, ite_eq_left valid]
    exact ans
  · rw [steps, ite_eq_right (not_lt.mpr bad)]
    obtain ⟨z, path, ⟨zero, ctrl⟩, fr, pre⟩ := invalid_exact room a r g bad
    have frame := fr.mono invalid_subset
    refine ⟨z, path, ⟨?_, header_frame a frame, words_frame r frame, ctrl,
      fun lt => (not_lt.mpr bad lt).elim, fun _ => fr⟩, frame, prefixIn_mono pre invalid_subset⟩
    rw [SamplingABI.test, ite_eq_right (not_lt.mpr bad)]
    exact zero

theorem result_of_width (room : ctl < W.hi) (wide : width (w+p) ≤ (W.env 0).width)
    (a : Header m q c p) (r : Words m i u) (hq : 0 < q) (hp : 1 ≤ p)
    (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) (hi : i < 2^indexSize q c p) (hu : u < 2^h p) :
    Runs W text m (ticks p) writes (Result m q c p i u) :=
  (exact_of_width room wide a r hq hp hw hc hi hu).runs.mono
    (Finset.Subset.refl _) (steps_le q c hp i u) (fun _ _ res => res)

/-- The public ABI contract for composition. The frame also preserves the
two words, all header fields and the entire caller area above control. -/
theorem runs_of_width (room : ctl < W.hi) (wide : width (w+p) ≤ (W.env 0).width)
    (a : Header m q c p) (r : Words m i u) (hq : 0 < q) (hp : 1 ≤ p)
    (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) (hi : i < 2^indexSize q c p) (hu : u < 2^h p) :
    Runs W text m (ticks p) writes (fun z => Answer z (SamplingABI.test q c p i u)) :=
  (result_of_width room wide a r hq hp hw hc hi hu).result (fun _ _ res => res.answer)

end CVPRelease.Attempt
