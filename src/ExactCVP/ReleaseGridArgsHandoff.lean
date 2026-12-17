import ExactCVP.ReleaseGridArgsPhysical

/-!
# Passing the tolerance to both hot calls

An upstream client supplies one positive pair at 132/133. It can be
any unreduced pair. When it comes from a saved grid entry, the decoded
margin is the one for that particular position.
-/

namespace CVPRelease.GridArgs

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun)
open Spec (Basis Coeff)
open CVP.Parameters (Schedule hot cold labels table)


variable {m n o x y d i : ℕ} {A : Basis m n} {c : Schedule} {v w : Memory}

theorem tolerance_formula (n xb yb p : ℕ) :
    let r := p + 13
    let z := n + xb + yb + 1 + r + 3
    toleranceTime n xb yb p = (1+3*r+z*z)*3 := rfl

structure Handoff (A : Basis m n) (c : Schedule) (o x y : ℕ) (v w : Memory) : Prop where
  result : Result c n (height A) o w
  pair : Tolerance c n x y w
  frame : SameOutside toleranceWrites v w
  unchanged : High v w
  samples : 256 < o → Samples A c (MoveStream.read v n o (hotCount A c)) w

theorem handoff_exact (out : Result c n (height A) o v) (pair : GridRAM.PairAt v 132 (x,y))
    (hx : 0 < x) (hy : 0 < y) :
    ∃ w, ExactRun (window (toleranceWidth n x.size y.size)) toleranceText v w 3
      toleranceWrites ∧ Handoff A c o x y v w := by
  obtain ⟨w, path, tol⟩ := tolerance_exact out.counters.tags pair hx hy
  have kept := tolerance_high path.frame
  have saved := out.keep path.frame
  exact ⟨w, path, saved, tol, path.frame, kept, saved.original kept⟩

theorem handoff (out : Result c n (height A) o v) (pair : GridRAM.PairAt v 132 (x,y))
    (hx : 0 < x) (hy : 0 < y) :
    Runs (window (toleranceWidth n x.size y.size)) toleranceText v 3 toleranceWrites
      (Handoff A c o x y v) := by
  obtain ⟨w, path, h⟩ := handoff_exact out pair hx hy
  exact path.runs h

/-- In any effect monad, both lists consume the supplied scale and the
same full array. This statement keeps the tag draw and the search. -/
theorem Handoff.trial (h : Handoff A c o x y v w) (ho : 256 < o)
    {M : Type → Type} [Monad M] (supply : RecPlan.SupplyBits M) (t : Fin m → ℚ)
    (search : Warm.Search n M) (q : ℚ) :
    hotTrial A t supply w search (ratioAt w 134) q =
      Warm.trial A t ((x:ℚ)/y) q (MoveStream.read v n o (hotCount A c)) supply c search :=
  (h.samples ho).handoff t supply h.result.counters h.pair search q

/-- Specialization to a supplied pair from the high grid. This is a
conditional interpretation of the three words of code, with no fetch. -/
theorem grid_handoff (out : Result c n (height A) o v)
    (hd : 256 < d) (grid : WordsAt v d (GridRAM.pack (GridRAM.output A)))
    (hi : i < (GridRAM.output A).length)
    (pair : GridRAM.PairAt v 132 (GridRAM.output A)[i]) :
    let q := (GridRAM.output A)[i]
    Runs (window (toleranceWidth n q.1.size q.2.size)) toleranceText v 3 toleranceWrites
      (fun w => Handoff A c o q.1 q.2 v w ∧
        WordsAt w d (GridRAM.pack (GridRAM.output A)) ∧
        ratioAt w 134 = ActualTags.tolerance c n (GridRAM.pairValue v d i) ∧
        ratioAt w 134 = ActualTags.tolerance c n (GridRAM.pairValue w d i)) := by
  intro q
  have pos := pair_positive A hi
  have value (a : Memory) (data : WordsAt a d (GridRAM.pack (GridRAM.output A))) :
      GridRAM.pairValue a d i = (q.1:ℚ) / q.2 := by
    have atIndex := (GridRAM.pack_iff _).mp data i hi
    rw [GridRAM.pairValue, atIndex.1, atIndex.2, Int.cast_natCast, Int.cast_natCast]
  apply (handoff (x := q.1) (y := q.2) out pair pos.1 pos.2).result
  intro w _ h
  have saved := h.unchanged.grid hd grid
  exact ⟨h, saved, by rw [value v grid, h.pair.value], by rw [value w saved, h.pair.value]⟩

/-- The supplied pair can already be resident when the main fragment
starts. Its two words are preserved even during the power loops. -/
theorem keep_pair (fr : SameOutside writes v w) (pair : GridRAM.PairAt v 132 (x,y)) :
    GridRAM.PairAt w 132 (x,y) :=
  ⟨(fr 132 (by decide)).trans pair.1, (fr 133 (by decide)).trans pair.2⟩

#print axioms handoff
#print axioms Handoff.trial
#print axioms grid_handoff

end CVPRelease.GridArgs
