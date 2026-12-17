import ExactCVP.ReleaseGramRAMLoop

/-!
# From input widths to a complete run

A deliberately conservative recurrence suffices without any determinant
estimates. A tighter bound may be inserted using `AtCuts` and `gram_suffix`.
The machine uses two resident arrays, initially identical in content.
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

/-- Each step pays for the full numerator, even when the division is exact. -/
def cutWidth (w m : ℕ) : ℕ → ℕ
  | 0 => max 1 w
  | k+1 => projectWidth (cutWidth w m k) m

theorem cutWidth_mono (w m : ℕ) : Monotone (cutWidth w m) := by
  apply monotone_nat_of_le_succ
  intro k
  exact (word_le_dot _ _).trans (dot_le_project _ _)

theorem Small.widen {b : ℕ} (h : Small w A t) (le : w ≤ b) : Small b A t :=
  ⟨fun i j => (h.1 i j).trans le, fun j => (h.2 j).trans le⟩

theorem cut_fits (h : Small w A t) (k : ℕ) (hk : k ≤ n) :
    Small (cutWidth w m k) A t ∧ ScaleFits (cutWidth w m k) (GramCore.run A t k) := by
  have small := h.widen ((le_max_right 1 w).trans (cutWidth_mono w m (Nat.zero_le k)))
  refine ⟨small, ?_⟩
  induction k with
  | zero =>
    refine ⟨?_, small⟩
    rw [GramCore.run, cutWidth]
    exact (show ramBits (1 : ℤ) ≤ 1 by decide).trans (le_max_left ..)
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    have prev := h.widen ((le_max_right 1 w).trans (cutWidth_mono w m (Nat.zero_le k)))
    rw [show k = i.val from rfl, GramCore.run_succ]
    exact step_fits i prev (ih (by omega) prev)

theorem cuts_of_width (h : Small w A t) (width : 3*cutWidth w m (n-1) ≤ W.width) :
    AtCuts W A t := by
  intro i
  have sizes := cut_fits h i.val i.isLt.le
  have le := cutWidth_mono w m (show i.val ≤ n-1 by omega)
  exact ⟨_, sizes.1, sizes.2, by omega⟩

/-- A full run begins with both copies of the original table and target
present. There are no entry assumptions on 213, 215, 220 or scratch. -/
structure GramInput (p q : ℕ) (A : Data m n) (t : Column m) (s : Mem) : Prop where
  dim : s 210 = (m : ℤ)
  pivot : s 211 = (p : ℤ)
  original : s 212 = (q : ℤ)
  denom : s 214 = 1
  count : s 216 = (n : ℤ)
  xs : Packed s q A t
  ys : Packed s p A t

theorem GramInput.start (h : GramInput p q A t s) :
    Snapshot p q A t (GramCore.run A t 0) 0 s :=
  ⟨h.dim, by simpa using h.pivot, by simpa using h.original, h.denom, h.count, h.xs, h.ys⟩

structure GramResult (p q w : ℕ) (A : Data m n) (t : Column m) (u : Mem) : Prop where
  final : Snapshot p q A t (GramCore.run A t n) n u
  bound : ScaleFits (cutWidth w m n) (GramCore.run A t n)
  control : u ctl = 1

theorem gram_exact (lay : GramLayout W p q m n) (input : GramInput p q A t s)
    (hx : Small w A t) (width : 3*cutWidth w m (n-1) ≤ W.width) :
    ∃ u, ExactRun W gramText s u (gramTicks m n) (gramWrites p m n) ∧ GramResult p q w A t u := by
  obtain ⟨u, path, out, ctrl⟩ := gram_suffix lay (cuts_of_width hx width) n 0
    (Nat.zero_add n) input.start
  exact ⟨u, path, out, (cut_fits hx n le_rfl).2, ctrl⟩

theorem gram_runs (lay : GramLayout W p q m n) (input : GramInput p q A t s)
    (hx : Small w A t) (width : 3*cutWidth w m (n-1) ≤ W.width) :
    Runs W gramText s (gramTicks m n) (gramWrites p m n) (GramResult p q w A t) := by
  obtain ⟨_, path, post⟩ := gram_exact lay input hx width
  exact path.runs post

theorem gram_placed {P : Prog} {z : RamState} (lay : GramLayout W p q m n)
    (input : GramInput p q A t z.mem) (hx : Small w A t)
    (width : 3*cutWidth w m (n-1) ≤ W.width)
    (live : z.halted = false) (here : At P z.pc (gramProgram z.pc)) :
    ∃ u, Placed W P z u gramText (gramTicks m n) (gramWrites p m n) (GramResult p q w A t) := by
  obtain ⟨_, path, post⟩ := gram_exact lay input hx width
  exact place path post live here

#print axioms cutWidth
#print axioms cut_fits
#print axioms gram_runs
#print axioms gram_placed

end CVPRelease.GramRAM
