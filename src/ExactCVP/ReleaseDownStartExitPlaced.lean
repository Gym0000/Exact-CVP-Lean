import ExactCVP.ReleaseDownStartExitCode

/-! # Exact paid exit in an arbitrary enclosing machine program -/

namespace CVPRelease.DownStart

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis Coeff)
open LevelReuse (Cache)
open PickScan (Fraction)
open WindowStep (inputBits)
open Spine (plan)
open SpineRAM (top)
open FlagImage (Local)

variable {m n a d g L j : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {sq : Fin n → ℚ} {entry mid z : State} {P : Program}

open SpineRise (Exec Path fetch fetchWrites)
open LinftySVP.Algorithm.Structured.Op renaming eval → opEval, instruction → opInstr,
  writeAddress → opWrite

variable {i k f ch b c w : ℕ} {xs : List (Coeff (n-k))}

def exitWordBound (d w : ℕ) := 2*((exitWindow d w).env 0).width+1

structure ExitPlaced (d : ℕ) (P : Program) (entry z : State) (L : ℕ) : Prop where
  live : entry.halted = false
  site : At P entry.pc (exitProgram entry.pc)
  limit : entry.pc+22 ≤ L
  out : ExitWords d entry.mem z.mem
  exec : PickScan.Execution (exitWindow d (exitWidth d entry.mem)) exitText exitWrites
    P entry z 22 22 L
  access : AtSteps P 22 entry (SpineRise.Inside (firstField d) (firstField d+2))
  prices : SpineRAM.Metered P entry z 22 (max d L).size
    (exitWordBound d (exitWidth d entry.mem)) exitWrites
  paid : Local P entry z (exitCost d (exitWidth d entry.mem) L)

/-- No interpretation of the signed sources is needed to place this adapter.
The entry and return states can be fixed before the choice of host. -/
theorem exit_placed (high : 279 ≤ d) (ptr : entry.mem 217 = (d : ℤ))
    (live : entry.halted = false) :
    ∃ z, ExitWords d entry.mem z.mem ∧ ∀ P, At P entry.pc (exitProgram entry.pc) →
      ∀ L, entry.pc+22 ≤ L → ExitPlaced d P entry z L := by
  let w := exitWidth d entry.mem
  let W := exitWindow d w
  obtain ⟨v,path,out⟩ := exit_path high ptr
  have runs : Runs W exitText entry.mem 22 exitWrites (fun m => m = v) :=
    ⟨v,22,path.steps,le_rfl,rfl,path.frame,path.writes⟩
  have regs : ∀ r ∈ exitWrites, r ≤ 256 := by intro r hr; rw [mem_exit] at hr; omega
  have size : (lowered exitText).size ≤ W.hi := by rw [exit_size]; exact le_trans (by decide) high
  obtain ⟨z,k,eq,go⟩ := PickScan.placed exit_checked size regs runs live
  subst v
  refine ⟨z,out,fun P here L lim => ?_⟩
  have exec := go P here L lim
  rw [Attempt.steps_unique exec.path path.steps] at exec
  have test := path.watch P entry rfl live here L lim
  have big : max d L < 2^(max d L).size := Nat.size_le.mp le_rfl
  have guards : AtSteps P 22 entry
      (SpineRAM.jumpOK (max d L).size (exitWordBound d w)) := by
    intro i lt e he on op get r dest eq
    obtain ⟨toPC,wd⟩ := (test i lt e he on op get).2 r dest eq
    exact ⟨(toPC.trans (le_max_right ..)).trans_lt big,
      wd.trans (by change (W.env 0).width ≤ 2*(W.env 0).width+1;omega)⟩
  have data := exec.data
  rw [← exec.pc] at data
  have metered := SpineRAM.metered data exec.span.run exec.stores guards
    (show W.hi < 2^(max d L).size from (le_max_left ..).trans_lt big) le_rfl
  refine ⟨live,here,lim,out,exec,fun i lt e he on op get => (test i lt e he on op get).1,
    metered,⟨⟨22,?_,exec.span.run⟩,exec.time,exec.live⟩⟩
  exact Nat.le_mul_of_pos_left _ (by omega)

namespace ExitPlaced
variable (h : ExitPlaced d P entry z L)
include h

theorem runs :
    Runs (exitWindow d (exitWidth d entry.mem)) exitText entry.mem 22
      exitWrites (ExitWords d entry.mem) :=
  ⟨z.mem,22,h.exec.path,le_rfl,h.out,h.exec.frame,h.exec.pre⟩

theorem keep (r : ℕ) (hr : 160 ≤ r ∧ r ≤ 179 ∨ 185 ≤ r) : z.mem r = entry.mem r :=
  exit_keep h.exec.frame r hr

theorem prefix_keep (hj : j ≤ 22) {e : State} (he : e ∈ (run P j entry).support) :
    ∀ r, 160 ≤ r ∧ r ≤ 179 ∨ 185 ≤ r → e.mem r = entry.mem r :=
  exit_keep (h.exec.stores.frame j hj e he)

/-- In particular the *signed* operands of indirect reads are positive.
The two possible addresses are the descriptor's split and cap words. -/
theorem load (hj : j < 22) {e : State} (he : e ∈ (run P j entry).support)
    {dst src : ℕ} (get : P[e.pc]? = some (.load dst src)) :
    e.mem src = ((d-14+7 : ℕ) : ℤ) ∨ e.mem src = ((d-14+8 : ℕ) : ℤ) := by
  have on := (h.exec.data j hj e he).1
  have r := (h.access j hj e he on _ get).2.1 _ _ rfl
  unfold firstField at r
  omega

end ExitPlaced

/-- Raw return. This works even if neither descriptor value is nonnegative. -/
theorem signed_exit (high : 279 ≤ d) (ptr : entry.mem 217 = (d : ℤ))
    (live : entry.halted = false) (here : At P entry.pc (exitProgram entry.pc)) :
    let w := exitWidth d entry.mem
    let L := entry.pc+22
    Runs (exitWindow d w) exitText entry.mem 22 exitWrites (ExitWords d entry.mem) ∧
    PrefixIn exitText entry.mem 22 exitWrites ∧
    ∃ z, ExitPlaced d P entry z L ∧ run P 22 entry = PMF.pure z ∧ z.pc = L ∧
      z.halted = false ∧ z.time ≤ entry.time + exitCost d w L ∧
      SameOutside exitWrites entry.mem z.mem ∧ WritePrefix P entry 22 exitWrites ∧
      ExitWords d entry.mem z.mem ∧ (∀ r, 160 ≤ r → r < 180 → z.mem r = entry.mem r) ∧
      ∀ r, 257 ≤ r → z.mem r = entry.mem r := by
  intro w L
  obtain ⟨z,out,go⟩ := exit_placed high ptr live
  have h := go P here L le_rfl
  exact ⟨h.runs,h.exec.pre,z,h,h.exec.span.run,h.exec.pc,h.exec.live,
    h.paid.time,h.exec.frame,h.exec.stores,out,fun r l u => h.keep r (by omega),
    fun r lo => h.keep r (by omega)⟩

#print axioms exit_placed
#print axioms ExitPlaced.load
#print axioms ExitPlaced.prefix_keep
#print axioms signed_exit
end CVPRelease.DownStart
