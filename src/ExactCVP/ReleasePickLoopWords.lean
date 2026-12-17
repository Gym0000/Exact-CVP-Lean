import ExactCVP.ReleasePickLoopSchedule

/-! # A word-level interface for callers -/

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

variable {entry : State}

theorem source_of_header
    (header : WordsAt u 200 [↑d.nb, ↑d.ns, ↑d.db, ↑d.ds, ↑m, ↑n])
    (variance : WordsAt u 208 [p.num, p.den]) : Source (view u d m) d p n u := by
  simp only [wordsAt_cons, wordsAt_nil, and_true] at header variance
  obtain ⟨nb, ns, db, ds, len, rank⟩ := header
  exact ⟨⟨nb, ns, db, ds, len, fun _ => rfl, fun _ => rfl⟩, rank, variance.1, variance.2⟩

def resultWords (xs : Fin m → ℚ) (s : ℚ) (n : ℕ) : List ℤ :=
  let i := Pick.choose xs s n
  [↑i, ↑(Pick.lowerCut xs s n i).val, ↑(Pick.upperCut xs s n i).val,
    ↑(Pick.gap xs s n i), ↑(power n i)]

theorem Answer.words (h : Answer a d p xs s n u) :
    WordsAt u 50 (resultWords xs s n) ∧ u 206 = (Pick.N n : ℤ) ∧
    u 44 = (ell n : ℤ) ∧ u 45 = (Pick.count n : ℤ) ∧ u 46 = 0 := by
  refine ⟨?_, h.final.dy, h.final.log, h.final.count, h.final.left⟩
  simp only [resultWords, wordsAt_cons, wordsAt_nil, and_true]
  exact ⟨h.saved.index, h.saved.lo, h.saved.hi, h.saved.gap, h.saved.pow⟩

theorem Source.words (src : Source a d p n u) :
    WordsAt u 200 [↑d.nb, ↑d.ns, ↑d.db, ↑d.ds, ↑m, ↑n] ∧
    WordsAt u 208 [p.num, p.den] ∧ view u d m = a := by
  simp only [wordsAt_cons, wordsAt_nil, and_true]
  refine ⟨⟨src.nb, src.ns, src.db, src.ds, src.len, src.rank⟩, ⟨src.vn, src.vd⟩, ?_⟩
  funext r
  rw [view, src.num, src.den]

/-- This entry point uses exactly eight registers, omitting the two slots
where the pair kernel expects computed arguments. -/
theorem word_runs (hn : 0 < n) (sep : Apart d m writes)
    (header : WordsAt u 200 [↑d.nb, ↑d.ns, ↑d.db, ↑d.ds, ↑m, ↑n])
    (variance : WordsAt u 208 [p.num, p.den])
    (hx : ∀ r, Represents (view u d m r) (xs r)) (hs : Represents p s) :
    Runs (searchWindow (view u d m) d p n) text u (ticks m n) writes
      (fun v => WordsAt v 50 (resultWords xs s n) ∧ v 206 = (Pick.N n : ℤ) ∧
        v 44 = (ell n : ℤ) ∧ v 45 = (Pick.count n : ℤ) ∧ v 46 = 0 ∧
        Source (view u d m) d p n v) := by
  apply (intrinsic hn sep hx hs (source_of_header header variance)).result
  intro v _ h
  obtain ⟨w, dy, log, count, zero⟩ := h.words
  exact ⟨w, dy, log, count, zero, h.source⟩

/-- The exact geometric interpretation is available separately. No ranking
or order assumptions on the input occur in the machine proof. -/
theorem Answer.geometry (ans : Answer a d p xs s n u) (hn : 0 < n) (hm : m ≤ n)
    (hs : 0 < s) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : (Fin m → ℝ) →ₗ[ℝ] E) (gs : ∀ r, (xs r : ℝ) = ShortRank.gsSquared B r) :
    let i := Pick.choose xs s n
    let t := Real.sqrt (s : ℝ)
    Pick.WindowSpec B t n i ∧ u 51 = (Pick.k B (Pick.r t n i) : ℤ) ∧
      u 52 = (Pick.k B (Pick.upper t n i) : ℤ) ∧ u 53 = (Pick.rankGap B t n i : ℤ) := by
  intro i t
  have sq : (s : ℝ) = t^2 := (Real.sq_sqrt (by exact_mod_cast hs.le : (0:ℝ) ≤ s)).symm
  refine ⟨Pick.choose_spec_sqrt xs s B hm hn hs gs, ?_, ?_, ?_⟩
  · rw [ans.saved.lo, Pick.lowerCut_eq _ _ _ gs sq]
    rfl
  · rw [ans.saved.hi, Pick.upperCut_eq _ _ _ gs sq]
    rfl
  · rw [ans.saved.gap, Pick.gap_eq_rankGap _ _ _ gs sq]

#print axioms resultWords
#print axioms source_of_header
#print axioms word_runs
#print axioms Answer.geometry

end CVPRelease.PickLoop
