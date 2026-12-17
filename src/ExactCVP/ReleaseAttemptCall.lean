import ExactCVP.ReleaseAttemptBranch

/-!
# The physical Gaussian call

The step count of a returning fragment is unique. Use that fact to
identify the length of the bounded call without changing its memory,
placement, write prefix or charge witness.
-/

namespace CVPRelease.Attempt

open LinftySVP.Algorithm hiding h
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SamplingABI
open ExpLoop (Exact)
open ScalarBounds (ratBits exponentNum exponentDen exponentNum_nonneg exponentDen_pos
  CandidateBounds)
open IntegerSampler (ticket)

variable {W V : Window} {m n v : Memory} {t : Text} {l j w p i u : ℕ} {q c : ℚ} {k : ℤ}

/-- Placing a halt immediately after a fragment rules out a longer live return. -/
private theorem no_later_return (first : Steps W t m n l) (second : Steps V t m v j) :
    ¬ l < j := by
  intro lt
  let s : State := ⟨0, m, false, 0, 0⟩
  let f := fragment ctl (lowered t) 0
  let P := f ++ [.halt]
  have atZero : At P 0 f := (At.self P).left
  obtain ⟨x, _, pc, live, short⟩ := first s rfl
  obtain ⟨y, _, _, running, long⟩ := second s rfl
  have stop : P[x.pc]? = some .halt := by
    have endPC : x.pc = f.length := by simpa [s, f] using pc
    rw [endPC]
    simp [P]
  have full := (long P rfl atZero _ le_rfl).run
  have split : j = l + (1 + (j-l-1)) := by omega
  rw [split, run_add, (short P rfl atZero _ le_rfl).run, PMF.pure_bind,
    run_add, run_one, step_halt _ _ (live rfl) stop, PMF.pure_bind, run_halted _ _ _ rfl] at full
  have alive := running rfl
  rw [← ExpLoop.same_state full] at alive
  contradiction

theorem steps_unique (first : Steps W t m n l) (second : Steps V t m v j) : l = j :=
  le_antisymm (le_of_not_gt (no_later_return second first))
    (le_of_not_gt (no_later_return first second))

/-- The ABI ticket is the exact integer left by the Gaussian text in 20.
Cell 243 survives even though the subsequent comparison can use 21. -/
structure Evaluated (q c : ℚ) (p : ℕ) (k : ℤ) (z : Memory) : Prop extends Ready q c p k z where
  threshold : z 20 = (ticket q c (h p) k : ℤ)
  control : z 256 = 1

def callSteps (q c : ℚ) (p : ℕ) (k : ℤ) :=
  GaussRAM.steps (h p) (exponentNum q c k) (exponentDen q c)

theorem call_exact (room : ctl < W.hi) (wide : width (w+p) ≤ (W.env 0).width)
    (hq : 0 < q) (hp : 1 ≤ p) (bnd : CandidateBounds q c w p k) (a : Ready q c p k m) :
    Exact W GaussRAM.text m (callSteps q c p k) GaussRAM.writes (Evaluated q c p k) := by
  have size := (gauss_le w hp).trans wide
  have bx : bits (exponentNum q c k) ≤ 5*w+2*p+6 := bnd.exponent.num
  have by' : bits (exponentDen q c) ≤ 5*w+2*p+6 := bnd.exponent.den.trans (by omega)
  have hx := exponentNum_nonneg q c k
  have hy := exponentDen_pos hq c
  obtain ⟨z, l, path, _, out, fr, pre⟩ :=
    GaussRAM.runs_of_width room size a.inputs hx hy bx by'
  obtain ⟨_, ref, _⟩ := GaussRAM.exact_of_width room size a.inputs hx hy bx by'
  have count : l = callSteps q c p k := steps_unique path ref
  subst l
  exact ⟨z, path, ⟨⟨(fr 243 (by simp)).trans a.value, out.inputs⟩, out.answer, out.control⟩,
    fr, pre⟩

/-- The postcondition retains the actual unreduced fraction, the candidate,
and the exact threshold on either outcome of the ticket comparison. -/
def Decided (q c : ℚ) (p u : ℕ) (k : ℤ) (z : Memory) : Prop :=
  Evaluated q c p k z ∧ Answer z (if u < ticket q c (h p) k then some k else none)

theorem decide_exact (room : ctl < W.hi) (wide : h p+2 ≤ (W.env 0).width)
    (r : Words m i u) (hq : 0 < q) (hu : u < 2^h p) (ev : Evaluated q c p k m) :
    Exact W finishText m (finishSteps (ticket q c (h p) k) u) finishWrites
      (Decided q c p u k) := by
  have ht := (IntegerSampler.ticket_spec hq c (h p) k).1
  obtain ⟨z, path, ⟨out, ctrl⟩, fr, pre⟩ :=
    finish_exact room wide ev.threshold r.coin ht hu ev.value ev.control
  have ready : Ready q c p k z :=
    ⟨(fr 243 (by simp [finishWrites])).trans ev.value,
      ⟨(fr 210 (by simp [finishWrites])).trans ev.inputs.precision,
       (fr 211 (by simp [finishWrites])).trans ev.inputs.numerator,
       (fr 212 (by simp [finishWrites])).trans ev.inputs.denominator⟩⟩
  exact ⟨z, path, ⟨⟨ready, (fr 20 (by simp [finishWrites])).trans ev.threshold, ctrl⟩, out⟩,
    fr, pre⟩

def validSteps (q c : ℚ) (p u : ℕ) (k : ℤ) : ℕ :=
  13 + (callSteps q c p k + finishSteps (ticket q c (h p) k) u)

theorem valid_exact (room : ctl < W.hi) (wide : width (w+p) ≤ (W.env 0).width)
    (a : Header m q c p) (r : Words m i u) (hq : 0 < q) (hp : 1 ≤ p)
    (hw : ratBits q ≤ w) (hc : ratBits c ≤ w) (hu : u < 2^h p)
    (g : GateBits q c p i (W.env 0).width)
    (bnd : CandidateBounds q c w p (candidate q c p i)) :
    Exact W validText m (validSteps q c p u (candidate q c p i)) writes
      (Decided q c p u (candidate q c p i)) := by
  have small := (small_le _).trans wide
  have prec := precision_le hp
  have fit : h p+2 ≤ (W.env 0).width := by omega
  unfold validText validSteps
  apply (prepare_exact room wide a r hp hw hc g bnd).seq (Finset.Subset.refl _)
    (Finset.Subset.refl _)
  intro v fr ready
  apply (call_exact room wide hq hp bnd ready).seq gauss_subset finish_subset
  intro z fr' ev
  exact decide_exact room fit (words_frame r (fr.trans (fr'.mono gauss_subset))) hq hu ev

end CVPRelease.Attempt
