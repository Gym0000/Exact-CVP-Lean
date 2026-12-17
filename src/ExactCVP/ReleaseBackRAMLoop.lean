import ExactCVP.ReleaseBackRAMRow

/-! # The complete reverse pass, with the current resident vector at each test -/

namespace CVPRelease.BackRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec Small)
open Edge (Fits RowAt Log loopLog)
open ScoreRAM (Traced)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits

variable {W : Window} {s y : Mem} {p : Ports} {n k w : ℕ}
  {A : Table n} {b o v : Vec n}

/-- This proof-side log records every tick. The solution determines the
values seen by the observer and is never supplied to the program. -/
def updateLog (p : Ports) (A : Table n) (b o : Vec n) (hk : k ≤ n) (j : Fin k) : Log :=
  let i := j.castLE hk
  let answer := Backsolve.solve A b o k
  rowLog p A b o (current answer (i.val+1)) i (answer i)

def reverseLog (p : Ports) (A : Table n) (b o : Vec n) (hk : k ≤ n) : Log :=
  [none] ++ loopLog (updateLog p A b o hk) k le_rfl

def backLog (p : Ports) (A : Table n) (b o : Vec n) (hk : k ≤ n) : Log :=
  clearLog p n ++ reverseLog p A b o hk

/-- The remaining pure recursion, applied to the actual contents of the
output, must deliver the full answer. The growth budget is indexed by
the count before the next predecrement. -/
structure Inv (p : Ports) (k w : ℕ) (A : Table n) (b o : Vec n) (j : ℕ) (s : Mem) : Prop where
  input : Input p k A b o s
  live : Live p n j s
  cells : RowAt s p.out (current (Backsolve.solve A b o k) j)
  fit : Fits (capacity n w j) (current (Backsolve.solve A b o k) j)
  rest : Backsolve.loop A b o j (current (Backsolve.solve A b o k) j) = Backsolve.solve A b o k

theorem Inv.control {j : ℕ} (h : Inv p k w A b o j s) (l : Layout W p n) :
    Inv p k w A b o j (s.update ctl 1) := by
  have fr := (SameOutside.refl scratch s).update (by decide : ctl ∈ scratch) 1
  exact ⟨h.input.keep l (fr.mono scratch_sub), h.live.control, row_keep h.cells l fr,
    h.fit, h.rest⟩

theorem update_exact (l : Layout W p n) (hk : k ≤ n) (small : Small w A b o)
    (wide : width n w p.stride ≤ (W.env 0).width)
    (j : Fin k) (h : Inv p k w A b o (j.val+1) s) :
    ∃ y, Traced W rowBody s y (rowTicks n) (writes p.out n) (updateLog p A b o hk j) ∧
      Inv p k w A b o j.val y := by
  let i := j.castLE hk
  obtain ⟨val, eq, rest⟩ := current_step i h.rest
  obtain ⟨y, body, live, cells⟩ := row_exact i l h.input h.live h.cells small h.fit wide
  have fits := (Backsolve.invariant small i h.fit).1
  rw [show i.val = j.val from rfl] at eq val
  rw [eq] at cells fits
  rw [val] at body
  have sub : insert (p.out+i.val) scratch ⊆ writes p.out n :=
    Finset.insert_subset (Finset.mem_union_right _ (mem_rg.mpr
      ⟨Nat.le_add_right .., Nat.add_lt_add_left i.isLt _⟩)) scratch_sub
  exact ⟨y, body.enlarge sub, h.input.keep l (body.frame.mono sub), live, cells, fits, rest⟩

/-- Public result including all input data, zero suffix and final width. -/
structure Solved (p : Ports) (k w : ℕ) (A : Table n) (b o : Vec n) (s : Mem) : Prop where
  input : Input p k A b o s
  live : Live p n 0 s
  control : s ctl = 1
  values : RowAt s p.out (Backsolve.solve A b o k)
  suffix : ∀ i : Fin n, k ≤ i.val → s (p.out+i.val) = 0
  bound : ∀ i : Fin n, wordBits (s (p.out+i.val)) ≤ k * Backsolve.step n w

theorem reverse_exact (l : Layout W p n) (hk : k ≤ n) (h : Input p k A b o s)
    (live : Live p n 0 s) (zero : RowAt s p.out (fun _ : Fin n => 0))
    (small : Small w A b o) (wide : width n w p.stride ≤ (W.env 0).width) :
    ∃ y, Traced W reverseText s y (reverseTicks n k) (writes p.out n) (reverseLog p A b o hk) ∧
      Solved p k w A b o y := by
  obtain ⟨a, init, first⟩ := start_exact l hk h.args live
  have start : Inv p k w A b o k a := by
    refine ⟨h.keep l (init.frame.mono scratch_sub), first, ?_, ?_, ?_⟩
    · rw [current_start]
      exact row_keep zero l init.frame
    · rw [current_start]
      exact fun _ => Nat.zero_le _
    · rw [current_start]
      rfl
  obtain ⟨y, path, done, last⟩ := Traced.countdown (reg := 26) (b := rowBody)
    (I := Inv p k w A b o) (k := rowTicks n) (f := updateLog p A b o hk)
    l.room (ctrl_mem (p := p) (n := n)) (hk.trans l.bound)
    (fun _ => rowLog_length ..) (fun _ _ inv => inv.live.count) (fun _ _ inv => inv.control l)
    (fun j _ inv => update_exact l hk small wide j inv) start
  have cells := done.cells
  rw [current_end] at cells
  refine ⟨y, (init.enlarge scratch_sub).seq path, done.input, done.live, last, cells, ?_, ?_⟩
  · exact fun i hi => (cells i).trans (Backsolve.fixed A b o (fun _ => 0) i hi)
  · intro i
    rw [cells i]
    exact Backsolve.solve_bound small hk i

/-- End-to-end execution from uninitialized output and scratch. -/
theorem back_exact (l : Layout W p n) (hk : k ≤ n) (h : Input p k A b o s)
    (small : Small w A b o) (wide : width n w p.stride ≤ (W.env 0).width) :
    ∃ y, Traced W backText s y (backTicks n k) (writes p.out n) (backLog p A b o hk) ∧
      Solved p k w A b o y := by
  obtain ⟨a, clear, live, zero, _⟩ := clear_exact l h.args
  obtain ⟨y, pass, done⟩ := reverse_exact l hk (h.keep l clear.frame) live zero small wide
  exact ⟨y, clear.seq pass, done⟩

theorem back_run (l : Layout W p n) (hk : k ≤ n) (h : Input p k A b o s)
    (small : Small w A b o) (wide : width n w p.stride ≤ (W.env 0).width) :
    Runs W backText s (backTicks n k) (writes p.out n) (Solved p k w A b o) := by
  obtain ⟨_, path, done⟩ := back_exact l hk h small wide
  exact path.runs done

#print axioms reverse_exact
#print axioms back_exact
#print axioms back_run

end CVPRelease.BackRAM
