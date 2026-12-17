import ExactCVP.ReleaseTinyScanSchedule

/-! # Concrete machine, memory-only inputs and the score consumer -/

namespace CVPRelease.TinyScan

open LinftySVP.Algorithm (Memory bits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec digits solve)
open Tiny (leafCount)
open ScoreRAM (Traced)
open Edge (RowAt TableAt ExactRun Observed Log)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

variable {W : Window} {p : Ports} {n w a j L : ℕ} {C : Table n} {b : Vec n}
  {P : Program} {s z : State}

variable {m : ℕ} {A : Spec.Basis m n} {t : Fin m → ℚ} {u : Memory}

/-- The high endpoint and code limit are derived parameters. Neither is
required in a register. -/
theorem execution (l : Separate p n) (h : Input p C b s.mem) (f : Fits w C b)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) :
    ∃ z, Execution (machineWindow p n w) (s.pc+102) p w C b P s z := by
  obtain ⟨z, all⟩ := placed (concrete l w) h f (wide_enough ..) live
  exact ⟨z, all P code _ le_rfl⟩

theorem from_memory (l : Separate p n) (h : Args p n s.mem)
    (matrix : Edge.RegionFits s.mem p.matrix (n*n) w)
    (target : Edge.RegionFits s.mem p.target n w)
    (cache : Backsolve.Target (Edge.tableView s.mem p.matrix n n) (Edge.rowView s.mem p.target n) A t)
    (live : s.halted = false) (code : At P s.pc (program s.pc)) :
    ∃ z, Execution (machineWindow p n w) (s.pc+102) p w
      (Edge.tableView s.mem p.matrix n n) (Edge.rowView s.mem p.target n) P s z ∧
      Resources p n w P s z ∧
      readRows z.mem n = (Tiny.explore A t (Tiny.table A) n (fun _ => 0)).leaves := by
  have input : Input p (Edge.tableView s.mem p.matrix n n) (Edge.rowView s.mem p.target n) s.mem :=
    ⟨h, fun _ _ => rfl, fun _ => rfl⟩
  have fit : Fits w (Edge.tableView s.mem p.matrix n n) (Edge.rowView s.mem p.target n) :=
    ⟨matrix.rows, fun i => target i.val i.isLt⟩
  obtain ⟨z, e⟩ := execution l input fit live code
  exact ⟨z, e, e.resources l input fit live code, e.out.leaves cache⟩

def scoreBits (n w : ℕ) := w + n * Backsolve.step n (payload n w)
def scoreWindow (p : Ports) (n w : ℕ) :=
  ScoreRAM.window (stop p n + leafCount n) (scoreBits n w) n n

theorem score_layout (l : Separate p n) (mx : 258 ≤ p.matrix) (tv : 258 ≤ p.target) :
    ScoreRAM.TableLayout (scoreWindow p n w) p.matrix p.target (base p n) (stop p n)
      n n (leafCount n) := by
  have me := l.matrixEnd
  have te := l.targetEnd
  have lo : p.free + n ≤ stop p n := cursor_low ..
  have hi : (scoreWindow p n w).hi = stop p n + leafCount n := rfl
  have endRow : base p n + leafCount n * n = stop p n := rfl
  refine ⟨mx,tv,by unfold base; omega,by omega,by omega,by omega,by omega,hi.ge,?_,?_,?_⟩
  all_goals
    apply Finset.disjoint_left.mpr
    intro x hx hit
    rw [mem_rg] at hx hit
    omega

/-- Optional next call on the cache itself. No register or memory update
is interposed. The two lower bounds are specific to ScoreRAM's convention.
Scoring C and b need not be the original CVP objective. -/
theorem Output.select_run (out : Output p w C b u) (l : Separate p n) (f : Fits w C b)
    (mx : 258 ≤ p.matrix) (tv : 258 ≤ p.target) :
    Runs (scoreWindow p n w) ScoreRAM.selectText u (ScoreRAM.selectTicks (leafCount n) n n)
      (ScoreRAM.selectWrites (stop p n) (leafCount n))
      (ScoreRAM.Selected p.matrix p.target (base p n) (stop p n) (scoreBits n w)
        C b (candidates C b)) :=
  ScoreRAM.select_run (MixedRadix.count_pos n) (score_layout l mx tv) out.table
    (fun i j => (f.matrix i j).trans (Nat.le_add_right ..))
    (fun i => (f.target i).trans (Nat.le_add_right ..))
    (fun i j => (out.fit i j).trans (Nat.le_add_left ..)) (ScoreRAM.window_fits ..)

#print axioms execution
#print axioms from_memory
#print axioms score_layout
#print axioms Output.select_run

end CVPRelease.TinyScan
