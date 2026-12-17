import ExactCVP.ReleaseWarmClear
import ExactCVP.ReleaseGridInput
import ExactCVP.ReleaseTrialGate
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseFlagStage

/-!
# The trial controller's wire and the hot allocation

The two dimension words belong to Input.fields. The payload occupies 2*m*(n+1)
words starting at base+2. A nonempty target ends with a positive denominator,
so cleanliness rules out even a one-word overlap with the tape. At 0 by 0
both header words may actually be in the clean tail. The two unused words
before the shift keep even that header intact.
-/
namespace CVPRelease.HotSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open ActualTags (queries bitLift)
open TapeRAM (Tape image)
open Edge (ExactRun)

variable {m n p F : ℕ} {s : Memory} {B : Basis m n} {t : Fin m → ℚ}

/-- No scratch register appears in the entry convention. -/
structure Ports (p F m n : ℕ) (s : Memory) : Prop where
  base : s 239 = (p : ℤ)
  cols : s 240 = (n : ℤ)
  rows : s 241 = (m : ℤ)
  free : s 212 = (F : ℤ)

structure Entry (p F : ℕ) (B : Basis m n) (t : Fin m → ℚ) (s : Memory) : Prop
    extends Ports p F m n s where
  high : 265 ≤ p
  room : p + 2*m*(n+1) ≤ F
  wire : WordsAt s p (CVPRelease.Input.fields B t)
  clean : Guest.Clean F s

def bases (p F m n : ℕ) : WarmTargets.Bases :=
  ⟨F, p+2, p+2+2*(m*n), F+n, F+n+2*m⟩

def shift (F m n : ℕ) := F+n+2*m+2*m+2
def stop (F m n : ℕ) := WarmClear.limit (shift F m n) m n
def finish (F m n : ℕ) := WarmClear.Caches.finish (shift F m n) m n

theorem stop_eq (F m n : ℕ) :
    stop F m n = F + 2*n + 4*m + 8*(m*n+m) + 4 := by
  rw [stop, WarmClear.limit_eq, shift]
  omega

theorem finish_eq (F m n : ℕ) :
    finish F m n = F + 2*n + 4*m + 9*(m*n+m) + 4 + 2*(n*n+3*n+1) := by
  unfold finish WarmClear.Caches.finish WarmClear.Caches.rightCache WarmClear.Caches.leftCache
  rw [WarmClear.limit_eq, shift, CacheRAM.cells]
  omega

theorem order (F m n : ℕ) : F ≤ shift F m n ∧ shift F m n ≤ stop F m n ∧
    stop F m n ≤ finish F m n := by
  rw [stop_eq, finish_eq, shift]
  omega

theorem split (wire : WordsAt s p (CVPRelease.Input.fields B t)) :
    WarmTargets.MatrixAt s (p+2) B ∧ WarmTargets.ArrayAt s (p+2+2*(m*n)) t := by
  have data := DenomRAM.parsed_tail wire
  change WordsAt s (p+2) (Spec.fractions (Spec.rows B) ++ Spec.fractions (List.ofFn t)) at data
  obtain ⟨mat, tgt⟩ := WarmTargets.words_split.mp data
  rw [CVPRelease.Input.fractions_length, CVPRelease.Input.basis_rows_length] at tgt
  exact ⟨(WarmTargets.matrix_words ..).mpr mat, (WarmTargets.array_words ..).mpr tgt⟩

theorem Entry.low (e : Entry p F B t s) : 265 ≤ F :=
  e.high.trans ((Nat.le_add_right ..).trans e.room)

/-- The short interval in the controller contract suffices even with both headers. -/
theorem Entry.end_wire (e : Entry p F B t s) :
    p+2+2*(m*n)+2*m ≤ F ∨ (m = 0 ∧ n = 0 ∧ p ≤ F) := by
  have hp : p ≤ F := (Nat.le_add_right ..).trans e.room
  by_cases hm : m = 0
  · have cols : s (p+1) = (n : ℤ) := (wordsAt_cons.mp (wordsAt_cons.mp e.wire).2).1
    by_cases hn : n = 0
    · exact .inr ⟨hm, hn, hp⟩
    have last : p+1 < F := by
      by_contra! le
      rw [e.clean _ le] at cols
      omega
    left
    simp only [hm, Nat.zero_mul, Nat.mul_zero]
    omega
  left
  let i : Fin m := ⟨m-1, by omega⟩
  have word := ((split e.wire).2 i).den
  have pos := (t i).den_pos
  by_contra! small
  rw [e.clean _ (by dsimp [i]; omega)] at word
  omega

def warmWindow (F m n b : ℕ) := WarmTargets.window (shift F m n) n b

/-- The actual computational precondition. The entire allocation can be
dirty. Only the wire and the four direct input words are read initially. -/
structure Source (p F : ℕ) (B : Basis m n) (t : Fin m → ℚ) (s : Memory) : Prop
    extends Ports p F m n s where
  high : 265 ≤ p
  wire : WordsAt s p (CVPRelease.Input.fields B t)
  end_wire : p+2+2*(m*n)+2*m ≤ F ∨ (m = 0 ∧ n = 0 ∧ p ≤ F)

theorem Entry.source (e : Entry p F B t s) : Source p F B t s :=
  ⟨e.toPorts, e.high, e.wire, e.end_wire⟩

theorem Source.base_le (e : Source p F B t s) : p ≤ F := by
  have := e.end_wire
  omega

theorem Source.low (e : Source p F B t s) : 265 ≤ F := e.high.trans e.base_le

theorem Source.layout (e : Source p F B t s) (b : ℕ) :
    WarmTargets.Layout (warmWindow F m n b) (bases p F m n) m n := by
  have hi := e.high
  have room := e.end_wire
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, .inl le_rfl, ?sep⟩
  case sep =>
    apply Finset.disjoint_left.mpr
    intro i src dst
    simp only [WarmTargets.inputWords, WarmTargets.outputWords, bases,
      Finset.mem_union, mem_rg, WarmClear.matrix_end] at src dst
    rcases room with room | ⟨rfl, rfl, _⟩
    · omega
    · simp only [Nat.mul_zero] at dst
      omega
  all_goals
    simp only [bases, warmWindow, WarmTargets.window, shift, WarmClear.matrix_end]
    rcases room with room | ⟨rfl, rfl, _⟩
    · omega
    · try simp only [Nat.mul_zero]
      omega

theorem Source.apart (e : Source p F B t s) : WarmTargets.TapeApart (bases p F m n) m n := by
  apply Finset.disjoint_left.mpr
  intro i src dst
  simp only [bases, Finset.mem_union, mem_rg, WarmClear.matrix_end] at src dst
  rcases e.end_wire with room | ⟨rfl, rfl, _⟩ <;> omega

#print axioms bases
#print axioms Entry.end_wire
#print axioms Source.layout
#print axioms Source.apart
end CVPRelease.HotSetup
