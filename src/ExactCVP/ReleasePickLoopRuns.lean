import ExactCVP.ReleasePickLoopVisit

/-! # The complete outer loop and returning Runs interface -/

namespace CVPRelease.PickLoop

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open CVP.Parameters (ell)
open PickScan
open ExpLoop (Exact)

variable {m n i j H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}

/-- Fuel from the first outer guard to the guard after k completed visits.
The back edge is included, the final exit is charged separately. -/
def elapsed (xs : Fin m → ℚ) (s : ℚ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => elapsed xs s n k + (1+(visitSteps xs s n k + 2))

theorem elapsed_strict (xs : Fin m → ℚ) (s : ℚ) (n : ℕ) : StrictMono (elapsed xs s n) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [elapsed]
  omega

theorem elapsed_le (xs : Fin m → ℚ) (s : ℚ) (n k : ℕ) :
    elapsed xs s n k ≤ k*(47+34*m) := by
  induction k with
  | zero => simp [elapsed]
  | succ k ih =>
    rw [elapsed, Nat.succ_mul]
    have := visit_bound xs s n k
    omega

def fuel (xs : Fin m → ℚ) (s : ℚ) (n : ℕ) :=
  setupSteps n + (elapsed xs s n (Pick.count n) + 3)

def ticks (m n : ℕ) := 23 + 6*ell n + Pick.count n*(47+34*m)

theorem fuel_le (xs : Fin m → ℚ) (s : ℚ) (n : ℕ) : fuel xs s n ≤ ticks m n := by
  unfold fuel setupSteps ticks
  have := elapsed_le xs s n (Pick.count n)
  omega

/-- The same window covers computation of every argument, the scans and the fold. -/
def searchWindow (a : Fin m → Fraction) (d : Arrays) (p : Fraction) (n : ℕ) :=
  window d m (pairWidth (uniformBits a p n))

/-- Full result contract. The winning power in 54 can differ from the
last power in 207. Both the original descriptor and the data survive. -/
structure Answer {m : ℕ} (a : Fin m → Fraction) (d : Arrays) (p : Fraction)
    (xs : Fin m → ℚ) (s : ℚ) (n : ℕ) (u : Memory) : Prop where
  source : Source a d p n u
  final : Control n (Pick.count n) 0 u
  saved : Saved xs s n (Pick.choose xs s n) u
  range : 1 ≤ Pick.choose xs s n ∧ Pick.choose xs s n ≤ Pick.count n
  least : ∀ r, 1 ≤ r → r ≤ Pick.count n → u 53 ≤ (Pick.gap xs s n r : ℤ)
  first : ∀ r, 1 ≤ r → r < Pick.choose xs s n → u 53 < (Pick.gap xs s n r : ℤ)

theorem answer_of_head (hn : 0 < n) (src : Source a d p n u)
    (h : Head xs s n (Pick.count n) 0 u) : Answer a d p xs s n u := by
  obtain ⟨lo, hi, least⟩ := Pick.choose_min xs s hn
  have saved : Saved xs s n (Pick.choose xs s n) u := h.best.saved (Pick.count_pos hn)
  refine ⟨src, h.ctlWords, saved, ⟨lo, hi⟩, ?_, ?_⟩
  · intro r hr top
    rw [saved.gap]
    exact Int.ofNat_le.mpr (least _ hr top)
  · intro r hr top
    rw [saved.gap]
    exact Int.ofNat_lt.mpr (chosen_first xs s n hn _ hr top)

theorem candidates_exact (l : Layout W d m (pairWidth (uniformBits a p n))) (hn : 0 < n)
    (sep : Apart d m writes) (hx : ∀ r, Represents (a r) (xs r)) (hs : Represents p s)
    (src : Source a d p n u) (h : Head xs s n i j u) :
    Exact W candidates u (elapsed xs s n (Pick.count n) - elapsed xs s n i + 3)
      writes (Head xs s n (Pick.count n) 0) := by
  have ctrl : ctl ∈ writes := by decide
  have room := room_of_layout l
  induction j generalizing u i with
  | zero =>
    have endIndex : i = Pick.count n := h.ctlWords.total
    subst i
    rw [Nat.sub_self]
    have off : ¬0 < u 46 := by rw [h.ctlWords.left]; omega
    have wd : bits (u 46) ≤ (W.env 0).width := by rw [h.ctlWords.left]; exact Nat.zero_le _
    exact ⟨_, Steps.whileDone (r := r[46]) off l.room wd, h.transfer,
      (SameOutside.refl _ _).update ctrl 1, prefixIn_whileDone off ctrl⟩
  | succ j ih =>
    have count := h.ctlWords.total
    have on : 0 < u 46 := by rw [h.ctlWords.left]; omega
    have wd : bits (u 46) ≤ (W.env 0).width := by
      rw [h.ctlWords.left]
      exact room.counter (i := j+1) (by omega)
    obtain ⟨v, step, hv, fr, wr⟩ := visit_exact l hn sep hx hs src h
    obtain ⟨z, tail, out, frame, pre⟩ := ih (src.frame sep (fr.update ctrl 1)) hv.transfer
    have le := (elapsed_strict xs s n).monotone (show i+1 ≤ Pick.count n by omega)
    have decomp : elapsed xs s n (Pick.count n) - elapsed xs s n i + 3 =
        1 + visitSteps xs s n i + 2 +
          (elapsed xs s n (Pick.count n) - elapsed xs s n (i+1) + 3) := by
      rw [elapsed] at le ⊢
      omega
    rw [decomp]
    exact ⟨z, Steps.whileMore (r := r[46]) on l.room wd step tail, out,
      (fr.update ctrl 1).trans frame, prefixIn_whileMore on ctrl step wr pre⟩

/-- Exact composable path with a frame and a write restriction on every prefix.
The variance representation may even have zero numerator. -/
theorem exact_run (l : Layout W d m (pairWidth (uniformBits a p n))) (hn : 0 < n)
    (sep : Apart d m writes) (hx : ∀ r, Represents (a r) (xs r)) (hs : Represents p s)
    (src : Source a d p n u) :
    Exact W text u (fuel xs s n) writes (Answer a d p xs s n) := by
  apply (prepare_exact (xs := xs) (s := s) (room_of_layout l) src sep).seq
    (Finset.Subset.refl _) (Finset.Subset.refl _)
  intro v f head
  have start := src.frame sep f
  obtain ⟨z, path, out, fr, wr⟩ := candidates_exact l hn sep hx hs start head
  rw [elapsed, Nat.sub_zero] at path wr
  exact ⟨z, path, answer_of_head hn (start.frame sep fr) out, fr, wr⟩

theorem runs (l : Layout W d m (pairWidth (uniformBits a p n))) (hn : 0 < n)
    (sep : Apart d m writes) (hx : ∀ r, Represents (a r) (xs r)) (hs : Represents p s)
    (src : Source a d p n u) :
    Runs W text u (ticks m n) writes (Answer a d p xs s n) :=
  (exact_run l hn sep hx hs src).runs.mono (Finset.Subset.refl _) (fuel_le ..)
    (fun _ _ h => h)

theorem intrinsic (hn : 0 < n) (sep : Apart d m writes)
    (hx : ∀ r, Represents (a r) (xs r)) (hs : Represents p s) (src : Source a d p n u) :
    Runs (searchWindow a d p n) text u (ticks m n) writes (Answer a d p xs s n) :=
  runs (tight ..) hn sep hx hs src

#print axioms text
#print axioms ticks
#print axioms searchWindow
#print axioms exact_run
#print axioms runs
#print axioms intrinsic

end CVPRelease.PickLoop
