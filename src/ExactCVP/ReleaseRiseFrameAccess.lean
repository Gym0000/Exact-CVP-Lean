import ExactCVP.ReleaseRiseFrameSelector

/-! # All physical read addresses of the two fixed fragments -/

namespace CVPRelease.RiseFrame

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_seq fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg)
open Spec (Coeff)
open FlagImage (Local Stage)

open TapeRAM (Accesses Reads sources readsIn)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Algorithm.Structured.Op (eval instruction)
variable {F G R k w i j : ℕ} {m u v a b : Memory} {W : Window}
  {H : Program} {s t x y z : State} {xs : List (Coeff k)}

def entryReads : Finset ℕ := {20,159,164} ∪ Spill.registers fields
def exitReads (F : ℕ) : Finset ℕ := {20,41,113,159,218} ∪ rg F 9

private theorem save_sources {rs : List Reg} (k : ℕ) (h : ∀ r ∈ rs, r.val ∈ entryReads)
    (m : Memory) : readsIn entryReads (Spill.ops .save free k rs) m := by
  induction rs generalizing k m with
  | nil => trivial
  | cons r rs ih =>
    have hr := h _ List.mem_cons_self
    have step : readsIn entryReads (Spill.piece .save free r k) m := by
      have base : 164 ∈ entryReads := by decide
      have tmp : 20 ∈ entryReads := by decide
      simp [Spill.piece,Spill.scratch,Spill.transfer,free,readsIn,Reads,sources,lower,instruction,
        hr,base,tmp]
    exact ⟨step.1,step.2.1,step.2.2.1,ih (k+1) (fun _ hr' => h _ (List.mem_cons_of_mem _ hr')) _⟩

private theorem load_sources {rs : List Reg} (k : ℕ) (ok : Spill.Valid link rs)
    (hi : 265 ≤ F) (room : k+rs.length ≤ 9) (ptr : m link.val = (F : ℤ)) :
    readsIn (exitReads F) (Spill.ops .restore link k rs) m := by
  induction rs generalizing k m with
  | nil => trivial
  | cons r rs ih =>
    have saved := (Spill.head_effect ok (by omega : 258 ≤ F) ptr .restore k).1
    have step : readsIn (exitReads F) (Spill.piece .restore link r k) m := by
      have cell : F+k ∈ exitReads F := by
        rw [exitReads,Finset.mem_union,mem_rg]
        right
        rw [List.length_cons] at room
        omega
      have base : 159 ∈ exitReads F := by simp [exitReads]
      have tmp : 20 ∈ exitReads F := by simp [exitReads]
      have addr : m 159 = (F : ℤ) := ptr
      have add : ((F : ℤ)+k).toNat = F+k := by omega
      simp [Spill.piece,Spill.scratch,Spill.transfer,link,readsIn,Reads,sources,lower,instruction,
        eval,Finsupp.update_apply,addr,add,cell,base,tmp]
    rw [List.length_cons] at room
    exact ⟨step.1,step.2.1,step.2.2.1,ih (k+1) ok.tail (by omega) saved⟩

theorem Prologue.access (p : Prologue H F s x) :
    Accesses H s 31 entryReads (entryWrites F) := by
  obtain ⟨t,q,_⟩ := p.split
  have pl := p.site
  unfold enterCode at pl
  have tail := Compile.placed_right pl
  rw [Spill.saveCode,Spill.image_length,← q.next] at tail
  have save := save_sources (rs := fields) 0 (fun r hr =>
    Finset.mem_union_right _ (Spill.mem_registers.mpr ⟨r,hr,rfl⟩)) s.mem
  have loc : At H s.pc (TapeRAM.image (block (Spill.ops .save free 0 fields)) s.pc) := by
    change At H s.pc (fragment ctl (lowered (Spill.text .save free fields)) s.pc)
    rw [Spill.fixed]
    exact q.site
  have first := TapeRAM.block_reads q.checked.safe save p.start loc
  rw [Spill.ops_length] at first
  have ptr : t.mem 164 = (F : ℤ) := q.pointer
  have high := p.call.high
  have room : F+9 ≤ (beforeWindow F s.mem).hi := le_rfl
  have fit : bits (t.mem 164) ≤ ((beforeWindow F s.mem).env 0).width := by
    rw [ptr]
    exact address_word (by omega)
  have c := publish_checked (by omega) fit
  have rd : readsIn entryReads publish t.mem := by
    simp [publish,free,link,readsIn,Reads,sources,lower,instruction,entryReads]
  have last := TapeRAM.block_reads (P := H) c.safe rd q.live (by
    change At H t.pc (fragment ctl (lowered (block publish)) t.pc)
    rw [WalkAdvance.block_fixed publish t.pc 0]
    exact tail)
  exact ⟨TapeRAM.atSteps_join q.run_eq first last,p.control.2.2.1⟩

theorem Epilogue.access (p : Epilogue H F m y z) :
    Accesses H y 31 (exitReads F) exitWrites := by
  obtain ⟨t,mv,_,saved,q⟩ := p.split
  have high := saved.high
  have pl := p.site
  unfold leaveCode at pl
  have fit : outputWidth y.mem ≤ (afterWindow F m y.mem).width := le_max_right ..
  have room : F+9 ≤ (afterWindow F m y.mem).hi := le_rfl
  have c := capture_checked (by omega) fit
  have rd : readsIn (exitReads F) capture y.mem := by
    simp [capture,Transfers.ops,Transfers.op,outputs,free,readsIn,Reads,sources,lower,instruction,
      exitReads]
  have first := TapeRAM.block_reads (P := H) c.safe rd p.start (by
    change At H y.pc (fragment ctl (lowered (block capture)) y.pc)
    rw [WalkAdvance.block_fixed capture y.pc 0]
    exact Compile.placed_left pl)
  have loc : At H t.pc (TapeRAM.image (block (Spill.ops .restore link 0 fields)) t.pc) := by
    change At H t.pc (fragment ctl (lowered (Spill.text .restore link fields)) t.pc)
    rw [Spill.fixed]
    exact q.site
  have load := load_sources 0 restore_valid high (by decide) q.input
  have last := TapeRAM.block_reads q.checked.safe load q.start loc
  rw [Spill.ops_length] at last
  exact ⟨TapeRAM.atSteps_join mv first last,p.control.2.2.1⟩

#print axioms Prologue.access
#print axioms Epilogue.access

end CVPRelease.RiseFrame
