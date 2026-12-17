import ExactCVP.ReleaseRectPortsExamples

/-! # A nonzero placement followed by an explicit clobber of register 22 -/

namespace CVPRelease.RectPorts

open LinftySVP.Algorithm (Memory State Program run bits addressBits WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun)
open RectSetup (Bank Ports Space Raw Payload)
open Split (IntTable)
open LabelMaterial (Pairs)
open Twice (Cleared Pair selectPairs keepRows)
open Spec (Coeff)
open DualDedup (rows payload advance finish)
open RecoverRows (Region)

namespace Boundary

open RectSetup.Boundary (cleared shift ys matrix target)
open LinftySVP.Algorithm (init_wellFormed run_add run_one constState step_const)
open LabelMaterial (mids deltas idTable)
open DualDedup (kept)
open DedupPayload (group)

/-- The continuation begins at 681, after an actual destructive instruction. -/
def host (rest : Program) : Program :=
  [.halt, .halt] ++ (DualDedup.program 2 ++ (code 665 ++ ([.const 22 (-1)] ++ rest)))

theorem sites (rest : Program) :
    At (host rest) 2 (DualDedup.program 2) ∧
    Guest.Placed (host rest) 665 (code 665) ∧
    (host rest)[680]? = some (.const 22 (-1)) ∧
    Guest.Placed (host rest) 681 rest := by
  have all := (At.self (host rest)).right
  have rest₁ := Compile.placed_right all
  rw [DualDedup.program_length] at rest₁
  have rest₂ := Compile.placed_right rest₁
  rw [length] at rest₂
  exact ⟨all.left, Compile.placed_left rest₁, rest₂ 0 (by simp), Compile.placed_right rest₂⟩

variable {r : ℕ}

def tables (small : r = 3 ∨ r = 4) :=
  RectSetup.rectangle cleared shift (group X (pairs r)) ys (positive small) (by decide)

theorem compatible (small : r = 3 ∨ r = 4) : (tables small).Compatible :=
  cleared.rectangle_compatible shift (label r) _ _ _

/-- One real trajectory with no preinstalled kept data. The program
returns first at 665, then 680, and clobbers the old difference count.
Register 128 and the ordered pairs survive that write. -/
theorem transfer (small : r = 3 ∨ r = 4) (old : ℕ → ℤ) (rest : Program) :
    let s := start r old
    let H := host rest
    let p := bank src 300 r 1
    ∃ (k : ℕ) (t y w : State)
      (g : DualDedup.Group 300 cleared X shift (pairs r) (group X (pairs r)) t.mem),
      DualDedup.Returned 270 274 278 300 (mid r) (diff r) (idTable (pairs r)) H s t k ∧
      Return H p cleared g.arrays (tables small) shift t y ∧
      run H (k+15+1) s = PMF.pure w ∧ w.pc = 681 ∧ w.halted = false ∧ WellFormed w ∧
      w.mem 22 = -1 ∧ w.mem 128 = t.mem 22 ∧ w.mem 199 = old 199 ∧
      (∀ i, 120 ≤ i → i < 134 → w.mem i = y.mem i) ∧
      (∀ i ≥ 265, w.mem i = y.mem i) ∧
      Raw p cleared g.arrays (tables small) shift w.mem := by
  intro s H p
  obtain ⟨first, second, clobber, _⟩ := sites rest
  obtain ⟨l, e⟩ := installed small old
  obtain ⟨t, k, path, out⟩ := DualDedup.placed (t := s) l e rfl first
  have g := out.groupResult (ps := group X (pairs r)) rfl
  have entry := after_dual g (positive small) (ys := ys) (by decide) (resident r old)
    (RecoverRows.Boundary.clean _ _) path.frame
  have pc : t.pc = 665 := path.returnPC
  obtain ⟨y, ret⟩ := placed entry path.live (H := H) (by rw [pc]; exact second)
  have endPC : y.pc = 680 := by rw [ret.physical.pc, pc]
  have fetch : H[y.pc]? = some (.const 22 (-1)) := by rw [endPC]; exact clobber
  let w := constState y 22 (-1)
  have full : run H (k+15+1) s = PMF.pure w := by
    change run H (k+ticks+1) s = PMF.pure w
    rw [run_add, run_add, path.path, PMF.pure_bind, ret.run_eq, PMF.pure_bind,
      run_one, step_const _ _ _ _ ret.physical.live fetch]
  have well : WellFormed w := Verdict.run_wellFormed H (k+15+1) (s := s)
    (init_wellFormed s.mem) (by rw [full, PMF.mem_support_pure_iff])
  have same (i : ℕ) (hi : 120 ≤ i) : w.mem i = y.mem i := by
    change (y.mem.update 22 (-1)) i = _
    rw [Finsupp.update_apply, ite_eq_right (by omega)]
  have raw := ret.scratch (u := w.mem) (fun i lo _ => same i lo) (fun i _ => same i (by omega))
  have saved := (DualDedup.preserved l.high path.frame).caller 199 (by decide) (by decide)
  have hi : 300 ≤ finish 300 r 1 := by rw [DualDedup.finish_eq]; omega
  have orig : s.mem 199 = input r old 199 := ite_eq_left (by omega : 199 < finish 300 r 1)
  refine ⟨k, t, y, w, g, path, ret, full, ?_, ?_, well, ?_,
    raw.ports.lenY.trans g.delta.count.symm, (same 199 (by decide)).trans
      ((ret.path.frame 199 (by rw [mem_writes]; decide)).trans (saved.trans orig)),
    fun i lo _ => same i lo, fun i _ => same i (by omega), raw⟩
  · change y.pc + 1 = 681
    rw [endPC]
  · rfl
  · change (y.mem.update 22 (-1)) 22 = -1
    simp

end Boundary

#print axioms Boundary.host
#print axioms Boundary.sites
#print axioms Boundary.compatible
#print axioms Boundary.transfer

end CVPRelease.RectPorts
