import ExactCVP.ReleaseListStart

/-! # Reconstruct the top layer and its live child after the last pop -/
namespace CVPRelease.ListSpine
open LinftySVP.Algorithm (State Memory Program)
open FlagImage (Local Stage)
open RootReturn (Data Kept)
open GramScale (columns rhs)
open RiseLoop (base free)
open SpineLaw (Rows rank erase)
open CVPBase (gsLengthSq)
open CVP

variable {m n g a H unit grow : ℕ} {D : Data m n} {s u v z : State} {P : Program}

def pick (D : Data m n) := Projector.step D.A (variance D) n
abbrev children (D : Data m n) := Rows (rank D.A (variance D))
def arguments (D : Data m n) (F : ℕ) := ForestArgs.listArgs n D.d D.a (pick D).index F

def exitFee (D : Data m n) (H g a F pc : ℕ) :=
  DownStart.exitCost (H+14)
    (DownStart.layerWidth n (pick D).index F g a D.d D.a (Twice.inputDen D.A D.t)) (pc+22)

theorem exit_le (D : Data m n) (H g a pc : ℕ) {F G : ℕ} (le : F ≤ G) :
    exitFee D H g a F pc ≤ exitFee D H g a G pc := by
  unfold exitFee
  rw [DownStart.exit_cost_eq,DownStart.exit_cost_eq]
  unfold DownStart.layerWidth
  have := Nat.size_le_size le
  gcongr

noncomputable def ceiling (D : Data m n) (H g a grow : ℕ) := (desc D H g a).firstFree + n*grow

structure Ready (D : Data m n) (H g a grow : ℕ) (s : State)
    (xs : children D) (z : State) : Prop where
  live : z.halted = false
  prior : Kept H s.mem z.mem
  saved : RootReturn.Stored D H z.mem
  retained : z.mem 184 = (a:ℤ)
  cache : CacheRAM.Materialized a (LevelReuse.prepare D.A D.t) z.mem
  data : ∃ F ch, H+14 ≤ F ∧ F ≤ ceiling D H g a grow ∧ 265 ≤ ch ∧
    LayerTables.Context (arguments D F) (seed D) a xs.length m (pick D).cut.val ∧
    LayerScale.Feed (arguments D F) (columns D.A D.t) (rhs D.A D.t) (Twice.inputDen D.A D.t)
      g ch (pick D).cut.val xs (seed D) z

variable {xs : children D}

theorem finish (h : Descent D H g a P s v)
    (res : AuxRequest.Result (desc D H g a) v unit grow xs u)
    (site : Guest.Placed P u.pc (DownStart.exitProgram u.pc)) :
    ∃ z, Local P u z (exitFee D H g a (ceiling D H g a grow) u.pc) ∧
      z.pc = u.pc+22 ∧ Ready D H g a grow s xs z := by
  obtain ⟨r,mid,saved,path⟩ := h.actual
  have out := res.output
  have b := out.bank
  have md := b.metadata
  have first : H+14 ≤ (desc D H g a).firstFree := Nat.le_add_right ..
  have old : DownStart.Earlier (H+14) v.mem u.mem :=
    fun i hi lt => b.prior _ hi (lt.trans_le first)
  obtain ⟨_,cnt,words,room,cl⟩ := out.table
  have back : SpineLaw.read (rank D.A (variance D)) (erase xs) = xs := SpineLaw.read_erase _
  change u.mem 168 = ((SpineLaw.read (rank D.A (variance D)) (erase xs)).length:ℤ) at cnt
  change RSA.RAM.Lib.WordsAt u.mem (base u.mem) (ForestArgs.rowWords
      (SpineLaw.read (rank D.A (variance D)) (erase xs))) at words
  change base u.mem + (SpineLaw.read (rank D.A (variance D)) (erase xs)).length*
    rank D.A (variance D) ≤ free u.mem at room
  rw [back] at cnt words room
  have cells : Edge.TableAt u.mem (base u.mem) xs.get := (PeelRAM.words_iff ..).mp words
  have restore := DownStart.Restored.of_result (A:=D.A) (g:=g) (a:=a)
    (D:=(Twice.inputDen D.A D.t:ℤ)) h.original.start.schedule out.current
    ⟨md.ambient,md.rank,md.columns,md.denominator,md.records,md.cache⟩ b.cursor b.table.addr cnt
  have src := path.sources (xs:=xs) (k:=(pick D).cut.val) (enter h.request saved).2
    h.request.split old (Nat.le_of_lt_succ (pick D).cut.isLt) (first.trans b.floor)
    ((by decide : 256 < 265).trans_le res.high) room cells cl
  obtain ⟨_,_,ctx,z,call,_,pc,paid,_,_,_,ptr,addr,cache,_,feed⟩ :=
    DownStart.exit_original (A:=D.A) (t:=D.t) restore src out.live site
  have paid' : Local P u z (exitFee D H g a (ceiling D H g a grow) u.pc) := by
    have le := exit_le D H g a u.pc res.last
    obtain ⟨j,hj,e⟩ := paid.run
    exact ⟨⟨j,le_trans hj le,e⟩,paid.time.trans (Nat.add_le_add_left le _),paid.live⟩
  have fr : Kept (H+14) r.mem z.mem :=
    fun i lo lt => (call.keep _ (by omega)).trans
      ((old i lo lt).trans (path.output.saved i lo lt))
  have original := saved.stored.keep fr le_rfl (ptr.trans
    (by change (((H+14-14):ℕ):ℤ) = _; rw [Nat.add_sub_cancel]; exact saved.stored.pointer.symm))
  exact ⟨z,paid',pc,paid.live,saved.high.seq fr (Nat.le_add_right ..),original,addr,cache,
    free u.mem,base u.mem,first.trans b.floor,res.last,res.high,ctx,feed⟩

#print axioms exit_le
#print axioms finish
end CVPRelease.ListSpine
