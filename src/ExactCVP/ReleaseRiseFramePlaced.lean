import ExactCVP.ReleaseRiseFrameRuns

/-! # Physical splits at the last store and the first reload -/

namespace CVPRelease.RiseFrame

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_seq fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg)
open Spec (Coeff)
open FlagImage (Local Stage)

open LinftySVP.Algorithm (run_add)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
variable {F G R k w i j : ℕ} {m u v a b : Memory} {W : Window}
  {H : Program} {s t x y z : State} {xs : List (Coeff k)}

noncomputable def beforeWindow (F : ℕ) (m : Memory) := Spill.window F 9 (savedWidth m)
noncomputable def afterWindow (F : ℕ) (m b : Memory) :=
  Spill.window F 9 (max (savedWidth m) (outputWidth b))

/-- Both bases have eight-bit register names, so the two traversals
have the same cost. Each operand here is an original word. -/
noncomputable def spillCost (F : ℕ) (m : Memory) :=
  ∑ i : Fin fields.length, Spill.slotCost free fields[i.val] F i.val (m fields[i.val].val)

def spillBound (F w : ℕ) := 9 * (56 + 2 * addressBits F + w)
def enterBound (F w : ℕ) := spillBound F w + (64 + 2 * addressBits F)
def leaveBound (F w r : ℕ) := 69 + 3*r + spillBound F w
def timeBound (F w r budget : ℕ) := enterBound F w + (budget + leaveBound F w r)

theorem time_formula (F w r budget : ℕ) :
    timeBound F w r budget = budget + 1141 + 38 * addressBits F + 18 * w + 3 * r := by
  unfold timeBound enterBound leaveBound spillBound
  omega

theorem spillCost_le (hi : 265 ≤ F) (fit : savedWidth m ≤ w) :
    spillCost F m ≤ spillBound F w := by
  calc
    _ ≤ ∑ _i : Fin fields.length, (56 + 2 * addressBits F + w) :=
      Finset.sum_le_sum fun i _ => Spill.slotCost_le _ _ (by omega)
        (i.isLt.trans_le (by decide)) (save_fits (F := F) fit i.val i.isLt)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,fields_length]; rfl

private theorem four {os : Ops} {E : Finset ℕ}
    (c : Spill.Checked W os s.mem u E) (len : os.length = 4)
    (live : s.halted = false) (site : Guest.Placed H s.pc (ScheduleRAM.code (block os) 0)) :
    ∃ t, Spill.Checked W os s.mem t.mem E ∧ run H 4 s = PMF.pure t ∧
      t.halted = false ∧ t.pc = s.pc + 4 ∧ t.time = s.time + Clear.blockCharge os s.mem := by
  have loc : At H s.pc (fragment ctl (lowered (block os)) s.pc) := by
    rw [WalkAdvance.block_fixed os s.pc 0]
    exact site
  obtain ⟨t,mem,pc,running,spans⟩ := c.exactRun.steps s rfl
  have path := (spans H live loc _ le_rfl).run
  have clock := Clear.block_time c.safe live loc path
  have size : (lowered (block os)).size = 4 := by
    rw [← ScheduleRAM.code_length _ 0,ScheduleRAM.block_length,len]
  rw [len] at path
  rw [size] at pc
  exact ⟨t,mem.symm ▸ c,path,running live,pc,clock⟩

structure Prologue (H : Program) (F : ℕ) (s x : State) : Prop where
  start : s.halted = false
  site : Guest.Placed H s.pc enterCode
  path : Edge.ExactRun (beforeWindow F s.mem) enter s.mem x.mem 31 (entryWrites F)
  call : Call F s.mem x.mem
  run_eq : run H 31 s = PMF.pure x
  live : x.halted = false
  pc : x.pc = s.pc+31
  clock : x.time = s.time + spillCost F s.mem + (64 + 2 * addressBits F)
  split : ∃ t, Spill.Return H .save free F fields (savedWidth s.mem) s t ∧
    run H 4 t = PMF.pure x

structure Epilogue (H : Program) (F : ℕ) (m : Memory) (y z : State) : Prop where
  start : y.halted = false
  site : Guest.Placed H y.pc leaveCode
  path : Edge.ExactRun (afterWindow F m y.mem) leave y.mem z.mem 31 exitWrites
  result : Return F m y.mem z.mem
  run_eq : run H 31 y = PMF.pure z
  live : z.halted = false
  pc : z.pc = y.pc+31
  clock : z.time = y.time + copyCost y.mem + spillCost F m
  split : ∃ t, run H 4 y = PMF.pure t ∧ Copied y.mem t.mem ∧
    Saved F m t.mem ∧ Spill.Return H .restore link F fields
      (max (savedWidth m) (outputWidth y.mem)) t z

theorem enter_placed (h : Input F s.mem) (live : s.halted = false)
    (site : Guest.Placed H s.pc enterCode) : ∃ x, Prologue H F s x := by
  have hi := h.high
  have ptr : s.mem free.val = (F : ℤ) := h.free
  have pl := site
  unfold enterCode at pl
  obtain ⟨t,r⟩ := Spill.placed (d := .save) save_valid (by omega) ptr
    (save_fits (w := savedWidth s.mem) le_rfl) live (Compile.placed_left pl)
  have tail := Compile.placed_right pl
  rw [Spill.saveCode,Spill.image_length,← r.next] at tail
  let W := beforeWindow F s.mem
  have room : F+9 ≤ W.hi := le_rfl
  have old : t.mem 164 = (F : ℤ) := r.pointer
  have fit : bits (t.mem 164) ≤ (W.env 0).width := by rw [old]; exact address_word (by omega)
  obtain ⟨x,c,mv,on,pc,time⟩ := four (publish_checked (by omega) fit) rfl r.live tail
  obtain ⟨path,post⟩ := entry_path h r.checked r.ordered c
  refine ⟨x,live,site,path,post,?_,on,?_,?_,t,r,mv⟩
  · rw [show 31 = 3*fields.length+4 by rfl,r.resume,mv]
  · rw [pc,r.next]
    rfl
  · rw [time,publish_cost old,r.exact_time]
    rfl

theorem leave_placed (h : Saved F m y.mem) (live : y.halted = false)
    (site : Guest.Placed H y.pc leaveCode) : ∃ z, Epilogue H F m y z := by
  have hi := h.high
  let W := afterWindow F m y.mem
  have room : F+9 ≤ W.hi := le_rfl
  have pl := site
  unfold leaveCode at pl
  have fit : outputWidth y.mem ≤ W.width := le_max_right ..
  obtain ⟨t,c,mv,on,pc,time⟩ := four (capture_checked (by omega) fit) rfl live
    (Compile.placed_left pl)
  have cp := capture_result c
  have saved := h.copy cp
  have tail := Compile.placed_right pl
  rw [Transfers.length,show outputs.length+1 = 4 by rfl,← pc] at tail
  have anchor : t.mem link.val = (F : ℤ) := saved.anchor
  obtain ⟨z,r⟩ := Spill.placed (d := .restore) restore_valid (by omega) anchor
    (saved.fits (le_max_left _ (outputWidth y.mem))) on tail
  obtain ⟨path,post⟩ := exit_path h c r.checked r.ordered
  refine ⟨z,live,site,path,post,?_,r.live,?_,?_,t,mv,cp,saved,r⟩
  · rw [show 31 = 4+3*fields.length by rfl,run_add,mv,PMF.pure_bind,r.run_eq]
  · rw [r.next,pc]
    rfl
  · rw [r.exact_time,time,capture_cost]
    apply congrArg (y.time + copyCost y.mem + ·)
    apply Finset.sum_congr rfl
    intro i _
    have cell : t.mem (F+i.val) = m fields[i.val].val := saved.order i.val i.isLt
    rw [Spill.src,cell]
    rfl

#print axioms time_formula
#print axioms spillCost_le
#print axioms enter_placed
#print axioms leave_placed

end CVPRelease.RiseFrame
