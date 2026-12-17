import ExactCVP.ReleaseListMeterRun

/-! # Library runs and paid endpoints for the deterministic pieces -/

namespace CVPRelease.ListMeter

open LinftySVP.Algorithm (Program State)
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open FlagImage (Local)
open RootReturn (Data Kept)
open ListSpine (desc seed variance pick Entry Descent Ready children arguments)
open RiseLoop (base free)

variable {m n H g a slot grow b : ℕ} {D : Data m n} {s v u : State} {P : Program}

theorem local_le {z : State} {c : ℕ} (path : Local P s z c) (le : c ≤ b) :
    Local P s z b := by
  obtain ⟨j,bound,run⟩ := path.run
  exact ⟨⟨j,bound.trans le,run⟩,path.time.trans (Nat.add_le_add_left le _),path.live⟩

/-- The two library runs meet at exactly the installed descriptor state.
The actual loop fuel can exceed the length of its fixed instruction list. -/
theorem start_library (entry : Entry D H g a s) (h : Bounds D H g a s.pc grow b)
    (site : Guest.Placed P s.pc (ListSpine.descend s.pc)) :
    let C := LevelReuse.prepare D.A D.t
    let k := DownStart.fuel (CVPBase.gsLengthSq D.A) (variance D) C (seed D)
    let E := DownStart.writes (H+14) (desc D H g a).frames.length
    ∃ r v, RootReturn.Installed D H P s r ∧
      Runs (RootReturn.window H D.width) RootReturn.saveText s.mem 46
        (RootReturn.saveWrites H) (fun mem => mem = r.mem) ∧
      PrefixIn RootReturn.saveText s.mem 46 (RootReturn.saveWrites H) ∧
      SameOutside (RootReturn.saveWrites H) s.mem r.mem ∧
      Runs (DownStart.window a (H+14) C (seed D)) DownStart.text r.mem k E
        (fun mem => mem = v.mem) ∧
      PrefixIn DownStart.text r.mem k E ∧ SameOutside E r.mem v.mem ∧
      LinftySVP.Algorithm.run P (46+k) s = PMF.pure v ∧
      Local P s v (firstBound b) ∧ v.pc = s.pc+285 ∧ Descent D H g a P s v := by
  intro C k E
  obtain ⟨v,paid,pc,down⟩ := ListSpine.start entry site
  obtain ⟨r,mid,installed,path⟩ := down.actual
  obtain ⟨saved,pre,frame⟩ := installed.paid.library
  refine ⟨r,v,installed,saved,pre,frame,?_,path.trace.writes,path.trace.frame,?_,
    local_le paid (h.first entry.full),pc,down⟩
  · exact ⟨v.mem,k,path.trace.steps,le_rfl,rfl,path.trace.frame,path.trace.writes⟩
  · rw [installed.paid.resume]
    exact path.path

variable {xs : children D}

/-- Recover the two real return operands from the saved words, and
the child from the final flat table, including a zero row stride. -/
theorem restored (down : Descent D H g a P s v)
    (out : AuxRequest.Result (desc D H g a) v slot grow xs u) :
    DownStart.Restored m n g (Twice.inputDen D.A D.t) (H+14) a
        (free u.mem) (base u.mem) xs.length (pick D).index (pick D).cut.val (seed D) u.mem ∧
    DownStart.Sources (GramScale.columns D.A D.t) (GramScale.rhs D.A D.t)
      (Twice.inputDen D.A D.t) g a (H+14) D.d D.a (free u.mem) (base u.mem)
      (pick D).cut.val xs u.mem := by
  obtain ⟨r,mid,installed,path⟩ := down.actual
  have bank := out.output.bank
  have md := bank.metadata
  have floor : H+14 ≤ (desc D H g a).firstFree := Nat.le_add_right ..
  have old : DownStart.Earlier (H+14) v.mem u.mem :=
    fun i lo hi => bank.prior i lo (hi.trans_le floor)
  have cnt := bank.table.count
  change u.mem 168 = ((SpineLaw.erase xs).length : ℤ) at cnt
  simp only [SpineLaw.erase, List.length_map] at cnt
  have cells := bank.table.words
  have room := bank.table.fit
  change RSA.RAM.Lib.WordsAt u.mem (base u.mem) (SpineLaw.erase xs).flatten at cells
  change base u.mem + (SpineLaw.erase xs).flatten.length ≤ free u.mem at room
  rw [SpineLaw.flatten_erase xs] at cells room
  rw [ForestArgs.rowWords_length] at room
  refine ⟨DownStart.Restored.of_result (A:=D.A) down.original.start.schedule out.output.current
    ⟨md.ambient,md.rank,md.columns,md.denominator,md.records,md.cache⟩
    bank.cursor bank.table.addr cnt,?_⟩
  exact path.sources (ListSpine.enter down.request installed).2 down.request.split old
    (Nat.le_of_lt_succ (pick D).cut.isLt) (floor.trans bank.floor)
    ((by decide : 256 < 265).trans_le out.high) room ((PeelRAM.words_iff ..).mp cells) bank.clean

/-- The final placement is determined by the two preceding images. -/
theorem return_pc (down : Descent D H g a P s v)
    (out : AuxRequest.Result (desc D H g a) v slot grow xs u) : u.pc = s.pc+5437 := by
  obtain ⟨r,mid,installed,path⟩ := down.actual
  rw [out.output.location,RiseLoop.program_length,AuxRequest.length,path.next,installed.paid.next]

/-- The exit price at the actual frontier is covered even when the last
pop ends exactly at the ceiling. All memory assertions share one exit. -/
theorem finish_library (h : Bounds D H g a s.pc grow b) (down : Descent D H g a P s v)
    (out : AuxRequest.Result (desc D H g a) v slot grow xs u)
    (site : Guest.Placed P u.pc (DownStart.exitProgram u.pc)) :
    let F := free u.mem
    let w := DownStart.layerWidth n (pick D).index F g a D.d D.a (Twice.inputDen D.A D.t)
    DownStart.exitWidth (H+14) u.mem = w ∧ w ≤ returnBits b ∧
    Runs (DownStart.exitWindow (H+14) w) DownStart.exitText u.mem 22 DownStart.exitWrites
      (fun mem => DownStart.ExitWords (H+14) u.mem mem ∧ ForestArgs.Input (arguments D F) mem) ∧
    PrefixIn DownStart.exitText u.mem 22 DownStart.exitWrites ∧
    ∃ z, LinftySVP.Algorithm.run P 22 u = PMF.pure z ∧
      SameOutside DownStart.exitWrites u.mem z.mem ∧ Local P u z (lastBound b) ∧
      z.pc = s.pc+5459 ∧ Ready D H g a grow s xs z := by
  intro F w
  obtain ⟨ports,src⟩ := restored down out
  have loc := return_pc down out
  have limit : F ≤ ListSpine.ceiling D H g a grow := out.last
  have width : w ≤ returnBits b := by
    apply le_trans _ h.layer
    unfold w DownStart.layerWidth
    have := Nat.size_le_size limit
    gcongr
  obtain ⟨runs,pre,ctx,z,call,path,pc,paid,_,frame,_,ptr,addr,cache,_,feed⟩ :=
    DownStart.exit_original (A:=D.A) (t:=D.t) ports src out.output.live site
  have le : ListSpine.exitFee D H g a F u.pc ≤ lastBound b := by
    rw [loc]
    exact (ListSpine.exit_le D H g a _ limit).trans h.last
  refine ⟨ports.width src.fields,width,runs,pre,z,path,frame,local_le paid le,
    by rw [pc,loc],?_⟩
  obtain ⟨r,mid,saved,descended⟩ := down.actual
  have keep : Kept (H+14) r.mem z.mem := by
    intro i lo hi
    have before : i < (desc D H g a).firstFree := hi.trans_le (Nat.le_add_right ..)
    exact (call.keep i (by omega)).trans
      ((out.output.bank.prior i lo before).trans (descended.output.saved i lo hi))
  have header := saved.stored.keep keep le_rfl (ptr.trans
    (by rw [Nat.add_sub_cancel]; exact saved.stored.pointer.symm))
  exact ⟨paid.live,saved.high.seq keep (Nat.le_add_right ..),header,addr,cache,
    F,base u.mem,src.frontier,limit,out.high,ctx,feed⟩

#print axioms RootReturn.saveText
#print axioms DownStart.text
#print axioms DownStart.exitText
#print axioms local_le
#print axioms start_library
#print axioms restored
#print axioms return_pc
#print axioms finish_library

end CVPRelease.ListMeter
