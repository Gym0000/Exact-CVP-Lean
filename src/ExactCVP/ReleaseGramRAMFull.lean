import ExactCVP.ReleaseGramRAMCopy

/-!
# Complete table execution from one physical input

The input table at q contains n columns and the target. The output at p
has the same size and no content precondition. Neither address is baked
into the program. Only the original table must be protected from writes.
-/

namespace CVPRelease.GramRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GramCore (Column dot blend project)
open Edge (ExactRun Fits RowAt)
open LinftySVP.Algorithm renaming bits → ramBits, addressBits → addrBits, Memory → Mem,
  Program → Prog, State → RamState, run → ramRun
open GramCore (Data)
open Edge (TableAt FitsTable)
open GramCore (Table step)

variable {W : Window} {s u : Mem} {p q m n w k : ℕ} {A : Data m n} {t : Column m}
  {T : Table m n}

theorem full_rate (m n : ℕ) :
    2*fullTicks m n =
      16*((n+1)*m) + n*(n+1)*(23*m+17) + 2*n*(10*m+24) + 18 := by
  rw [fullTicks, Nat.mul_add, gram_rate, copyTicks]
  ring

/-- Use supplied cut bounds, for example if a separate analysis bounds
all the intermediate tables by a polynomial in the input size. -/
theorem full_of_cuts (lay : GramLayout W p q m n) (input : FullInput p q A t s)
    (hx : Small w A t) (width : w ≤ (W.env 0).width) (wide : AtCuts W A t) :
    ∃ u, ExactRun W fullText s u (fullTicks m n) (fullWrites p m n) ∧
      GramResult p q w A t u := by
  obtain ⟨a, init, ready⟩ := copy_exact lay input hx width
  obtain ⟨u, loop, out, ctrl⟩ := gram_suffix lay wide n 0 (Nat.zero_add n) ready.start
  exact ⟨u, (init.enlarge (copy_sub_full p m n)).seq (loop.enlarge (gram_sub_full p m n)),
    out, (cut_fits hx n le_rfl).2, ctrl⟩

theorem full_exact (lay : GramLayout W p q m n) (input : FullInput p q A t s)
    (hx : Small w A t) (width : 3*cutWidth w m (n-1) ≤ W.width) :
    ∃ u, ExactRun W fullText s u (fullTicks m n) (fullWrites p m n) ∧
      GramResult p q w A t u := by
  have le := (le_max_right 1 w).trans (cutWidth_mono w m (Nat.zero_le (n-1)))
  have ww : w ≤ (W.env 0).width := by simp only [Window.env]; omega
  exact full_of_cuts lay input hx ww (cuts_of_width hx width)

theorem full_runs (lay : GramLayout W p q m n) (input : FullInput p q A t s)
    (hx : Small w A t) (width : 3*cutWidth w m (n-1) ≤ W.width) :
    Runs W fullText s (fullTicks m n) (fullWrites p m n) (GramResult p q w A t) := by
  obtain ⟨_, path, post⟩ := full_exact lay input hx width
  exact path.runs post

theorem full_placed {P : Prog} {z : RamState} (lay : GramLayout W p q m n)
    (input : FullInput p q A t z.mem) (hx : Small w A t)
    (width : 3*cutWidth w m (n-1) ≤ W.width)
    (live : z.halted = false) (here : At P z.pc (fullProgram z.pc)) :
    ∃ u, Placed W P z u fullText (fullTicks m n) (fullWrites p m n)
      (GramResult p q w A t) := by
  obtain ⟨_, path, post⟩ := full_exact lay input hx width
  exact place path post live here

/-- Direct observations of all output fields, including the returned pointers. -/
theorem GramResult.read (h : GramResult p q w A t u) :
    u 214 = (GramCore.run A t n).denom ∧ TableAt u p (GramCore.run A t n).cols ∧
      RowAt u (p+n*m) (GramCore.run A t n).target ∧
      u 211 = ((p+n*m : ℕ) : ℤ) ∧ u 212 = ((q+n*m : ℕ) : ℤ) ∧ u 216 = 0 ∧
      Packed u q A t :=
  ⟨h.final.denom, h.final.ys.col, h.final.ys.target, h.final.pivot, h.final.original,
    by simpa using h.final.count, h.final.xs⟩

#print axioms full_rate
#print axioms full_runs
#print axioms full_placed
#print axioms GramResult.read

end CVPRelease.GramRAM
