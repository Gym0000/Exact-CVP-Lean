import ExactCVP.ReleasePickLoopSelect

/-! # One charged candidate, including the two scans at the shared site -/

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

/-- Exact length of the paid call at index i, including the gap clamp. -/
def callSteps (xs : Fin m → ℚ) (s : ℚ) (n i : ℕ) :=
  pairSteps (Pick.lowerCut xs s n i) (Pick.upperCut xs s n i)

/-- Specialize the scan's uniform run to a precise path length by placing
the identical text at zero. Steps then transports it to every caller. -/
theorem call_exact (l : Layout W d m (pairWidth (uniformBits a p n))) (hi : i ≤ Pick.count n)
    (sep : Apart d m writes) (hx : ∀ r, Represents (a r) (xs r)) (hs : Represents p s)
    (h : PairInput a d p n i u) :
    Exact W PickScan.pair u (callSteps xs s n i) pairWrites
      (fun v => Output xs s n i v ∧ PairInput a d p n i v) := by
  have apart := sep.sub pair_sub
  have fit := uniform_fit (a := a) (p := p) hi
  obtain ⟨v, k, path, _, out, frame, pre⟩ := pair_run l fit apart hx hs h
  have eq := (pair_schedule l fit apart hx hs (entry := LinftySVP.Algorithm.init u)
    h rfl (At.self _) path).1
  subst k
  exact ⟨_, path, out, frame, pre⟩

theorem callSteps_bound (xs : Fin m → ℚ) (s : ℚ) (n i : ℕ) :
    callSteps xs s n i ≤ visitsCost xs s n i := by
  unfold callSteps pairSteps scanSteps gapSteps visitsCost
  rw [pairTicks_eq]
  unfold Pick.visits
  have lo := (Pick.lowerCut xs s n i).isLt
  have hi := (Pick.upperCut xs s n i).isLt
  split_ifs <;> omega

def visitSteps (xs : Fin m → ℚ) (s : ℚ) (n i : ℕ) :=
  3 + (callSteps xs s n (i+1) + selectSteps xs s n i)

theorem visit_bound (xs : Fin m → ℚ) (s : ℚ) (n i : ℕ) :
    visitSteps xs s n i + 3 ≤ 47 + 34*m := by
  have cost := (callSteps_bound xs s n (i+1)).trans (visitsCost_le ..)
  unfold visitSteps selectSteps
  split <;> omega

theorem before_call (src : Source a d p n u) (sep : Apart d m writes)
    (b : Best xs s n i u) (f : SameOutside nextWrites u v) (c : Control n (i+1) j v) :
    PairInput a d p n (i+1) v ∧ Best xs s n i v := by
  refine ⟨(src.frame sep (f.mono next_sub)).pair c.dy c.pow, b.frame ?_⟩
  intro r lo hi
  exact f _ (by simp only [nextWrites, Finset.mem_insert, Finset.mem_singleton]; omega)

theorem after_call (c : Control n (i+1) j u) (b : Best xs s n i u)
    (f : SameOutside pairWrites u v) : Control n (i+1) j v ∧ Best xs s n i v :=
  ⟨c.frame fun r _ => f r (by rw [mem_pair]; omega),
    b.frame fun r _ _ => f r (by rw [mem_pair]; omega)⟩

/-- On return the next index and power, remaining count and selected
record all refer to the same prefix of the mathematical search. -/
theorem visit_exact (l : Layout W d m (pairWidth (uniformBits a p n))) (hn : 0 < n)
    (sep : Apart d m writes) (hx : ∀ r, Represents (a r) (xs r)) (hs : Represents p s)
    (src : Source a d p n u) (h : Head xs s n i (j+1) u) :
    Exact W visit u (visitSteps xs s n i) writes (Head xs s n (i+1) j) := by
  have room := room_of_layout l
  apply (next_exact room hn h.ctlWords).seq next_sub (Finset.Subset.refl _)
  intro v f c
  obtain ⟨args, best⟩ := before_call src sep h.best f c
  have hi : i+1 ≤ Pick.count n := by have := c.total; omega
  apply (call_exact l hi sep hx hs args).seq pair_sub select_sub
  rintro w g ⟨o, _⟩
  obtain ⟨cw, bw⟩ := after_call c best g
  obtain ⟨z, step, bz, frame, pre⟩ := select_exact room cw o bw
  refine ⟨z, step, ⟨cw.frame ?_, bz⟩, frame, pre⟩
  intro r hr
  exact frame r (by simp only [selectWrites, Finset.mem_insert, Finset.mem_singleton]; omega)

#print axioms visit
#print axioms call_exact
#print axioms visit_exact

end CVPRelease.PickLoop
