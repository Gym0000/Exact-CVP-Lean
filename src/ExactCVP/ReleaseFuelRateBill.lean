import ExactCVP.ReleaseFuelRatePath

/-! # First return and exact charges of all 790 instructions at arbitrary placement -/
namespace CVPRelease.FuelRate

open LinftySVP.Algorithm (State Program run run_one Instr deterministicState instructionCost
  WellFormed space)
open LinftySVP.Algorithm.Structured (At)
open LinftySVP.Layered (block)
open LinftySVP.Layered.Main (lowered)
open CorrFrame (Within)
open LinftySVP.Algorithm.Structured (fragment fragment_ifPos fragment_whilePos fragment_seq)
open LinftySVP.Layered.Main (ctl)
open RSA.Machine.Primitives (coinFree)

variable {H : Program} {s v u z : State} {i k a b : ℕ} {c : Call}

private theorem no_coins (t : LinftySVP.Algorithm.Structured.Stmt) (pc : ℕ) :
    (fragment ctl t pc).all Pilot.Relay.oldClean = coinFree t := by
  induction t generalizing pc with
  | skip => rfl
  | atom op => cases op <;> rfl
  | seq a b ih jh => rw [fragment_seq,List.all_append,ih,jh]; rfl
  | ifPos _ a b ih jh =>
    simp [fragment_ifPos, ih, jh, Pilot.Relay.oldClean, coinFree, Bool.and_comm]
  | whilePos _ a ih =>
    simp [fragment_whilePos, ih, Pilot.Relay.oldClean, coinFree]

theorem deterministic (pc : ℕ) : (ListFuel.program pc).all Pilot.Relay.oldClean = true := by
  simp only [ListFuel.program, ListReturn.program, CorrectionLoop.program, List.all_append,
    CorrSpace.program_clean, CorrPass.program_clean, CleanSetup.program, CorrFuel.code,
    no_coins, CleanSetup.clean, CorrFuel.clean]
  rfl

private theorem join (one : Within H s i s.pc a) (law : run H i s = PMF.pure v)
    (pc : v.pc = s.pc+a) (two : Within H v k v.pc b) :
    Within H s (i+k) s.pc (a+b) := by
  intro j hj w hw
  by_cases h : j < i
  · obtain ⟨lo,hi,on⟩ := one j h w hw
    exact ⟨lo,by omega,on⟩
  · rw [show j = i+(j-i) by omega, Input.continue_run law] at hw
    obtain ⟨lo,hi,on⟩ := two _ (by omega) w hw
    exact ⟨by omega,by omega,on⟩

private theorem block_inside {ops : LinftySVP.Layered.Main.Impl.Kit.Ops} {E : Finset ℕ} {w : ℕ}
    (r : ScheduleRAM.Return H ops w i E s v) (len : (lowered (block ops)).size = i) :
    Within H s i s.pc i := by
  have h := CorrPass.text_within (r.checked.exactRun r.len).steps r.start
    (P := H) r.site
  rw [len] at h
  exact h

private theorem suffix_inside {d : FinishRate.Call} {r : ℚ} {B : ℕ}
    (h : FinishRate.Placed d r H u z k B) (live : u.halted = false)
    (here : Guest.Placed H u.pc (ListReturn.program u.pc)) :
    Within H u k u.pc 683 := by
  obtain ⟨w,y,l,m,p,j,t,hist,rfl⟩ := h.stages
  unfold ListReturn.program at here
  have start := Compile.placed_left here
  unfold CorrectionLoop.program at start
  obtain ⟨_,alloc,_⟩ := (CorrSpace.space_exact hist.entry).1
  have first := CorrPass.text_within alloc.steps live (P := H) (Compile.placed_left start)
  rw [CorrSpace.size] at first
  have middle := block_inside hist.save rfl
  have pc₁ : w.pc = u.pc+66 := hist.alloc.pc
  have pc₂ : p.pc = u.pc+302 := by rw [hist.pass.pc,hist.save.next,pc₁]
  have site := Compile.placed_right here
  rw [CorrectionLoop.length, ← pc₂] at site
  have last := CorrPass.text_within hist.clean.phase.trace.steps hist.pass.live (P := H) site
  rw [CleanSetup.size] at last
  exact join first hist.alloc.law pc₁ (join middle hist.save.run_eq hist.save.next
    (join hist.pass.inside hist.pass.law hist.pass.pc last))

namespace Path

variable (h : Path c H s v u z i k)
include h

theorem inside : Within H s (i+(5+k)) s.pc 790 := by
  have site := h.first.here
  unfold ListFuel.program at site
  have f := CorrPass.text_within h.first.compute.paid.path h.first.ready.live
    (P := H) (Compile.placed_left site)
  rw [CorrFuel.text_size] at f
  exact join f h.first.compute.paid.law h.first.compute.pc
    (join (block_inside h.first.install rfl) h.first.install.run_eq h.first.install.next
      (suffix_inside h.last h.first.next.live h.first.site))

theorem fetch {j : ℕ} {w : State} (lt : j < i+(5+k)) (hw : w ∈ (run H j s).support) :
    ∃ op : Instr, H[w.pc]? = some op ∧ op ≠ .halt ∧ ∀ r, op ≠ .randBit r := by
  obtain ⟨op,read,on⟩ := CorrPass.fetch_live h.law h.last.live lt hw
  obtain ⟨lo,hi,_⟩ := h.inside j lt w hw
  obtain ⟨a,eq⟩ := Nat.exists_eq_add_of_le lo
  have len : a < (ListFuel.program s.pc).length := by rw [ListFuel.length]; omega
  have get := h.first.here a len
  rw [← eq, read] at get
  have clean := List.all_eq_true.mp (deterministic _) op (List.mem_of_getElem? get.symm)
  exact ⟨op,read,on,fun r bad => by subst op; contradiction⟩

theorem peak : WellFormed z ∧ z.peak ≤ max s.peak (space s.mem) + 2*(z.time-s.time) := by
  have pos : 0 < i+(5+k) := by omega
  obtain ⟨op,get,on,free⟩ := h.fetch pos (w := s) ((PMF.mem_support_pure_iff _ _).mpr rfl)
  exact Correction.peak_of_first h.law pos h.first.ready.live get on free

/-- Deterministic prefixes all the way through the resident loop. The
partial sums use the fetched opcodes and pre-instruction memories. -/
theorem billed : DenomRAM.Billed H s z (i+(5+k)) := by
  let T := i+(5+k)
  have step {j : ℕ} {w : State} (lt : j < T) (hw : run H j s = PMF.pure w) :
      ∃ op : Instr, H[w.pc]? = some op ∧
        run H 1 w = PMF.pure (deterministicState w op) := by
    have mem : w ∈ (run H j s).support := by rw [hw]; simp
    obtain ⟨op,get,on,free⟩ := h.fetch lt mem
    refine ⟨op,get,?_⟩
    rw [run_one]
    exact LinftySVP.Algorithm.step_deterministic H w op (h.inside _ lt _ mem).2.2 get on free
  have uniform (j : ℕ) : ∃ w, j ≤ T → run H j s = PMF.pure w := by
    induction j with
    | zero => exact ⟨s,fun _ => rfl⟩
    | succ j ih =>
      by_cases hj : j < T
      · obtain ⟨w,hw⟩ := ih
        obtain ⟨op,_,next⟩ := step hj (hw hj.le)
        exact ⟨_,fun _ => (Input.continue_run (hw hj.le) 1).trans next⟩
      · exact ⟨s,fun le => (hj le).elim⟩
  choose w hw using uniform
  have first : w 0 = s := Correction.pure_eq (hw 0 (Nat.zero_le _)).symm
  have last : w T = z := Correction.pure_eq ((hw T le_rfl).symm.trans h.law)
  let op (j : ℕ) := H[(w j).pc]?.getD .halt
  have each (j : ℕ) (hj : j < T) :
      H[(w j).pc]? = some (op j) ∧ run H 1 (w j) = PMF.pure (w (j+1)) ∧
      (w (j+1)).time = (w j).time + instructionCost (w j).mem (op j) := by
    obtain ⟨a,get,next⟩ := step hj (hw j hj.le)
    have eq : op j = a := by simp [op,get]
    have move := (Input.continue_run (hw j hj.le) 1).symm.trans (hw (j+1) hj)
    have state := Correction.pure_eq (move.symm.trans next)
    exact ⟨by rw [eq,get],move,by rw [state,eq]; rfl⟩
  refine ⟨w,op,hw,first,last,fun j hj => ⟨(each j hj).1,(each j hj).2.1⟩,?_⟩
  intro j hj
  induction j with
  | zero => simp [first]
  | succ j ih =>
    rw [(each j hj).2.2,ih (Nat.le_of_succ_le hj),Finset.sum_range_succ,Nat.add_assoc]

end Path

#print axioms deterministic
#print axioms Path.inside
#print axioms Path.peak
#print axioms Path.billed

end CVPRelease.FuelRate
