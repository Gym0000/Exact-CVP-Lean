import ExactCVP.ReleaseAuxLink
import ExactCVP.ReleaseDownStart
import ExactCVP.ReleaseRootReturn

/-! # Install the list descriptor and descend into the real projection plan -/
namespace CVPRelease.ListSpine
open LinftySVP.Algorithm (State Memory Program)
open FlagImage (Local Stage)
open RootReturn (Data Kept)
open GramScale (columns rhs)
open ForestLoop (Batch)
open PickScan (Fraction)
open CVPBase (gsLengthSq)

def descend (pc : ℕ) := RootReturn.save ++ DownStart.program (pc+46)
theorem descend_length (pc : ℕ) : (descend pc).length = 285 := by
  rw [descend,List.length_append,RootReturn.lengths.1,DownStart.program_length]

variable {m n g a H : ℕ} {D : Data m n} {s u v z : State} {P : Program}
def seed (D : Data m n) : Fraction := ⟨D.x,D.y⟩
def variance (D : Data m n) := SpineRise.ratio (seed D)
def desc (D : Data m n) (H g a : ℕ) : RiseLoop.Input m n :=
  ⟨D.A,D.t,variance D,seed D,LevelReuse.prepare D.A D.t,g,Twice.inputDen D.A D.t,H+14,a⟩

structure Entry (D : Data m n) (H g a : ℕ) (s : State) : Prop where
  save : RootReturn.Entry D H s
  full : LinearIndependent ℚ D.A.col
  positive : 0 < n
  split : 15*D.d ≤ n
  lay : LayerCache.Layout g H m n
  start : 265 ≤ a
  extent : a+CacheRAM.cells n ≤ H
  ptr : s.mem 162 = (g:ℤ)
  scale : s.mem 163 = Twice.inputDen D.A D.t
  cache : s.mem 188 = (a:ℤ)
  packed : GramRAM.Packed s.mem g (columns D.A D.t) (rhs D.A D.t)
  cells : CacheRAM.Materialized a (LevelReuse.prepare D.A D.t) s.mem

theorem Entry.positiveWidth (h : Entry D H g a s) : 0 < variance D := by
  change (0:ℚ) < ((D.x:ℤ):ℚ) / ((D.y:ℤ):ℚ)
  have pos := h.save.inputs.valid
  exact div_pos (by exact_mod_cast pos.1) (by exact_mod_cast pos.2)

theorem enter (h : Entry D H g a s) (r : RootReturn.Installed D H P s u) :
    DownStart.Original D.A D.t g a (H+14) (seed D) u.mem ∧
      DownStart.Fields (H+14) D.d D.a u.mem := by
  have high := h.lay.front
  have byField : DownStart.Fields (H+14) D.d D.a u.mem := by
    apply DownStart.Fields.of_words (ds:=D.words) rfl _ rfl rfl
    rw [Nat.add_sub_cancel];exact r.stored.words
  obtain ⟨ambient,rank,_,_,_,_,_,_,_,num,den,_⟩ := h.save.source
  have copy : DownStart.Earlier H s.mem u.mem := r.high
  have cache := SpineRAM.cache_keep (v:=u.mem) h.cells (fun i lo hi =>
    copy _ ((by decide : 257 ≤ 265).trans (h.start.trans lo)) (hi.trans_le h.extent))
  refine ⟨⟨⟨by omega,h.lay.high,h.lay.stop.trans (Nat.le_add_right ..),h.start,
    h.extent.trans (Nat.le_add_right ..)⟩,h.positive,r.free,by rw [Nat.add_sub_cancel];exact r.stored.pointer,
    ?_,?_,?_,?_,?_,?_,?_,copy.packed ((by decide : 257 ≤ 265).trans h.lay.high)
      h.lay.stop h.packed,?_,r.clean⟩,byField⟩
  · exact (r.bank _ (by decide) (by decide) (by decide)).trans ambient
  · exact (r.bank _ (by decide) (by decide) (by decide)).trans rank
  · exact (r.bank _ (by decide) (by decide) (by decide)).trans h.ptr
  · exact (r.bank _ (by decide) (by decide) (by decide)).trans h.scale
  · exact (r.bank _ (by decide) (by decide) (by decide)).trans num
  · exact (r.bank _ (by decide) (by decide) (by decide)).trans den
  · exact (r.bank _ (by decide) (by decide) (by decide)).trans h.cache
  · rw [DownStart.canonical_cache];exact cache

def firstFee (D : Data m n) (H a pc : ℕ) :=
  RootReturn.fee H D.width + DownStart.cost a (H+14) n
    (WindowStep.inputBits (LevelReuse.prepare D.A D.t) (seed D)) (pc+285)

structure Descent (D : Data m n) (H g a : ℕ) (P : Program) (s v : State) : Prop where
  request : Entry D H g a s
  original : AuxRequest.Original (desc D H g a) (columns D.A D.t) (rhs D.A D.t) v
  actual : ∃ u mid, RootReturn.Installed D H P s u ∧
    DownStart.Placed (columns D.A D.t) (rhs D.A D.t) (Twice.inputDen D.A D.t) g a
      (H+14) (gsLengthSq D.A) (variance D) (seed D) P u mid v (u.pc+239)

theorem start (h : Entry D H g a s) (site : Guest.Placed P s.pc (descend s.pc)) :
    ∃ v, Local P s v (firstFee D H a s.pc) ∧ v.pc = s.pc+285 ∧ Descent D H g a P s v := by
  unfold descend at site
  obtain ⟨u,r⟩ := RootReturn.install h.save (Compile.placed_left site)
  have more := Compile.placed_right site
  rw [RootReturn.lengths.1,← r.paid.next] at more
  have src := (enter h r).1
  obtain ⟨_,_,mid,v,actual,_,pc,live,mv,_,_,out,_⟩ := DownStart.original
    h.full h.positiveWidth rfl src r.paid.path.live more
  have md := out.metadata
  have lo := h.lay.front
  have le : H ≤ (desc D H g a).firstFree :=
    le_trans (Nat.le_add_right H 14) (Nat.le_add_right ..)
  have data : AuxRequest.Original (desc D H g a) (columns D.A D.t) (rhs D.A D.t) v :=
    ⟨⟨h.positive,by change 257 ≤ H+14;omega,h.positiveWidth,rfl,out.spine,
      ⟨md.ambient,md.rank,md.columns,md.scale,md.origin,md.base⟩,out.clean,live⟩,
      GramRebase.original ..,h.full,out.packed,⟨h.lay.high,h.lay.stop.trans le⟩⟩
  rw [r.paid.next] at mv pc
  exact ⟨v,r.paid.localRun.join mv,pc,h,data,u,mid,r,actual⟩

#print axioms descend
#print axioms descend_length
#print axioms enter
#print axioms start
end CVPRelease.ListSpine
