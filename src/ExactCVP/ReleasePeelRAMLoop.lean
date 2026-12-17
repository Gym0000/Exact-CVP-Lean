import ExactCVP.ReleasePeelRAMRound

/-! # Repeated visits to a single middle site -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.PeelRAM
open LayerInit (Source Valid nextSource)

open Edge (ExactRun)

/-- The write set uses the active lengths of the hit and output lists. -/
noncomputable def loopWrites (a : Source) : ℕ → Finset ℕ
  | 0 => {ctl}
  | j+1 => bodyWrites a ∪ loopWrites (nextSource a) j

noncomputable def loopBudget (a : Source) : ℕ → ℕ
  | 0 => 3
  | j+1 => (LayerInit.middleBudget a + 10) + loopBudget (nextSource a) j

theorem control_mem (a : Source) (j : ℕ) : ctl ∈ loopWrites a j := by
  induction j generalizing a with
  | zero => simp [loopWrites]
  | succ j ih => exact Finset.mem_union_right _ (ih (nextSource a))

/-- An ordered record of the actual CPU states. In the last case the
machine executes the failed test and the exit transfer. -/
inductive History (W : Window) (P : Image) (B : ℕ) : Source → CPU → CPU → ℕ → Prop where
  | done {a : Source} {s z : CPU} (level : a.j = 0) (entry : Entry a B s.mem)
      (run : execute P 3 s = PMF.pure z) (mem : z.mem = s.mem.update ctl 1) :
      History W P B a s z 3
  | more {a s x w v y back z t k} (step : Round W P a B s x w v y back t)
      (rest : History W P B (nextSource a) back z k) :
      History W P B a s z (cycleTicks a t+k)

structure LoopReturn (W : Window) (P : Image) (a : Source) (B : ℕ) (s z : CPU) (k : ℕ) : Prop where
  history : History W P B a s z k
  path : ExactRun W loop s.mem z.mem k (loopWrites a a.j)
  run : execute P k s = PMF.pure z
  bound : k ≤ loopBudget a a.j
  entry : Entry (bottom a) B z.mem
  valid : Valid (bottom a)
  enough : Enough W (bottom a) B

variable {W : Window} {P : Image} {a : Source} {B k j t : ℕ} {s x w v y back z : CPU}

theorem exit_path (h : Valid a) (e : Entry a B s.mem) (level : a.j = 0)
    (ok : Enough W a B) :
    ExactRun W loop s.mem (s.mem.update ctl 1) 3 (loopWrites a a.j) := by
  have off : ¬0 < s.mem 102 := by rw [e.input.level,level]; omega
  have wide : mag (s.mem 102) ≤ (W.env 0).width := by rw [e.input.level]; exact ok.level
  have ctrl := control_mem a a.j
  exact ⟨Steps.whileDone off (ok.room h) wide,(SameOutside.refl _ _).update ctrl 1,
    prefixIn_whileDone off ctrl⟩

theorem exit_return (h : Valid a) (e : Entry a B s.mem) (level : a.j = 0)
    (ok : Enough W a B) (run : execute P 3 s = PMF.pure z) (mem : z.mem = s.mem.update ctl 1) :
    LoopReturn W P a B s z 3 := by
  refine ⟨.done level e run mem,?_,run,?_,?_,?_,?_⟩
  · rw [mem]; exact exit_path h e level ok
  · rw [level,loopBudget]
  · rw [bottom_zero level,mem]; exact e.ctrl h
  · rw [bottom_zero level]; exact h
  · rw [bottom_zero level]; exact ok

theorem loop_done (h : Valid a) (e : Entry a B s.mem) (level : a.j = 0)
    (ok : Enough W a B) (live : s.halted = false) (placed : At P s.pc (LayerInit.code loop s.pc)) :
    ∃ z, LoopReturn W P a B s z 3 := by
  obtain ⟨z,mem,_,_,all⟩ := (exit_path h e level ok).steps s rfl
  exact ⟨z,exit_return h e level ok (all P live placed _ le_rfl).run mem⟩

theorem loop_more (level : a.j = j+1) (r : Round W P a B s x w v y back t)
    (rest : LoopReturn W P (nextSource a) B back z k) :
    LoopReturn W P a B s z (cycleTicks a t+k) := by
  have dep : (nextSource a).j = j := by rw [next_level,level,Nat.add_sub_cancel]
  have sub : loopWrites a a.j = bodyWrites a ∪ loopWrites (nextSource a) (nextSource a).j := by
    rw [level,loopWrites,dep]
  have first := r.path.enlarge (show bodyWrites a ⊆ loopWrites a a.j by
    rw [sub]; exact Finset.subset_union_left)
  have tail := rest.path.enlarge (show loopWrites (nextSource a) (nextSource a).j ⊆ loopWrites a a.j by
    rw [sub]; exact Finset.subset_union_right)
  rw [r.mem] at tail
  have wide : mag (s.mem 102) ≤ (W.env 0).width := by rw [r.start.input.level]; exact r.enough.level
  have ctrl := control_mem a a.j
  refine ⟨.more r rest.history,
    ⟨Steps.whileMore r.on (r.enough.room r.valid) wide first.steps tail.steps,
    (first.frame.update ctrl 1).trans tail.frame,
    prefixIn_whileMore r.on ctrl first.steps first.writes tail.writes⟩,
    LayerJoin.follow r.run rest.run,?_,?_,?_,?_⟩
  · rw [level,loopBudget,← dep]
    exact Nat.add_le_add r.bound rest.bound
  · rw [bottom_step level]; exact rest.entry
  · rw [bottom_step level]; exact rest.valid
  · rw [bottom_step level]; exact rest.enough

/-- The recursive argument is the value tested in register 102. All of
the recursive calls are made at the original guard PC in the caller image. -/
theorem walk (h : Valid a) (high : 257 < a.p) (e : Entry a B s.mem)
    (ok : Enough W a B) (live : s.halted = false)
    (placed : At P s.pc (LayerInit.code loop s.pc)) :
    ∃ z k, LoopReturn W P a B s z k := by
  induction j : a.j generalizing a s with
  | zero =>
    obtain ⟨z,r⟩ := loop_done h e j ok live placed
    exact ⟨z,3,r⟩
  | succ i ih =>
    obtain ⟨x,w,v,y,back,t,r⟩ := round h high e j ok live placed
    have dep : (nextSource a).j = i := by rw [next_level,j,Nat.add_sub_cancel]
    obtain ⟨z,k,rest⟩ := ih r.nextValid r.nextHigh r.next r.nextEnough r.live r.placed dep
    exact ⟨z,_,loop_more j r rest⟩

theorem LoopReturn.placed (r : LoopReturn W P a B s z k) (live : s.halted = false)
    (atPC : At P s.pc (LayerInit.code loop s.pc)) :
    Groups.Returned W (s.pc+473) P s loop (loopBudget a a.j) (loopWrites a a.j)
      (Entry (bottom a) B) z k :=
  certify r.path r.run live atPC le_rfl r.bound r.entry

theorem LoopReturn.runs (r : LoopReturn W P a B s z k) :
    Runs W loop s.mem (loopBudget a a.j) (loopWrites a a.j)
      (fun m => m = z.mem ∧ Entry (bottom a) B m) :=
  ⟨_,_,r.path.steps,r.bound,⟨rfl,r.entry⟩,r.path.frame,r.path.writes⟩

#print axioms loop_done
#print axioms loop_more
#print axioms walk
#print axioms LoopReturn.runs

end CVPRelease.PeelRAM
