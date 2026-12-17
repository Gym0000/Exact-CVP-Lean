import ExactCVP.ReleaseFreshHead
import ExactCVP.ReleaseTreeAppend

/-! # The physical boundary between a newly drawn matrix and the prepared sampler -/
namespace CVPRelease.FreshForest
open LinftySVP.Algorithm (Memory State Program)
open ForestLoop (Batch cursor Turn Ready Frame)
open TreeHead (Args Entry keyed Delivery)
open EndLeaf (Request)
open CVP.BinaryFiber (Maps)
open FlagImage (Stage)
open RSA.RAM.Lib (WordsAt)
open RSA.RAM.Lib.Compose (mem_rg)
open GDD.Prob (iidList)

variable {D c : ℕ}

def edge (t : Batch) (a : Args) : TreeEdge.Args :=
  ⟨a.j,(a.draw t.d t.r).raw,a.cap,a.used,a.concat,a.remaining⟩

def code (mode : Bool) (pc : ℕ) :=
  pre mode pc ++ TreeAppend.image (pc+(offset mode+35))

theorem length (mode : Bool) (pc : ℕ) : (code mode pc).length = (offset mode+35)+1637 := by
  rw [code,List.length_append,pre_length,TreeAppend.image_length]

def reserve (t : Batch) (q : Request t.d t.r D c) :=
  2*(15*t.d*t.r) + t.n*t.n + t.n + c*(2+2*t.n) + q.reader.count + t.n +
    (t.k+t.cap+1)*TreeAppend.cellRate t.n t.j

variable {t : Batch} {b : Ports} {q : Request t.d t.r D c} {mode : Bool} {a : Args}
    {old : Memory} {s v z : State} {left step pc : ℕ} {xs ys : List t.Row}
    {P : Program} {M : Maps (15*t.d) t.r}

theorem free_bounds (mode : Bool) (t : Batch) (a : Args) (c : ℕ) :
    (a.draw t.d t.r).next ≤ (tables mode t a c).free ∧
    (tables mode t a c).free ≤ (a.draw t.d t.r).next + c*(2+2*t.n) := by
  cases mode
  · exact ⟨le_rfl,Nat.le_add_right ..⟩
  · exact ⟨Nat.le_add_right ..,le_rfl⟩

theorem floorEq (mode : Bool) (t : Batch) (a : Args) (q : Request t.d t.r D c)
    (pc : ℕ) (M : Maps (15*t.d) t.r) :
    TreeEdge.floorAddr (job mode t a q pc M) = (tables mode t a c).free :=
  min_eq_left (Nat.le_add_right ..)

theorem dest_eq (mode : Bool) (t : Batch) (a : Args) (q : Request t.d t.r D c)
    (pc : ℕ) (M : Maps (15*t.d) t.r) :
    (job mode t a q pc M).dst = (tables mode t a c).free + q.reader.count + t.n := rfl

theorem space (h : 265 ≤ a.p) :
    TreeEdge.Layout (job mode t a q pc M) (edge t a) := by
  have hi : a.p ≤ (a.draw t.d t.r).raw := by
    simp only [MatrixDraw.Params.raw,MatrixDraw.Params.diag,MatrixDraw.Params.square,Args.draw]
    omega
  refine ⟨(by decide : 256 < 265).trans_le (h.trans hi),?_⟩
  rw [floorEq]
  exact (free_bounds mode t a c).1

theorem Out.entry (out : Out mode t a q s M v) :
    TreeEdge.Input (job mode t a q s.pc M) (edge t a) v.mem := by
  have b := out.saved
  exact ⟨out.input,⟨b.dim,b.cols,b.level,out.rawPtr,b.cap,b.used,b.concat,b.remaining⟩,
    out.resident.raw⟩

theorem Out.clean (out : Out mode t a q s M v) (clean : Guest.Clean a.p s.mem) :
    Guest.Clean (job mode t a q s.pc M).stop v.mem := by
  have lo := (TreeHead.Cached.grow a t.d t.r).trans (free_bounds mode t a c).1
  intro i hi
  have floor := le_trans (Nat.le_add_right (job mode t a q s.pc M).dst _) hi
  rw [dest_eq] at floor
  exact (out.tail i (by omega)).trans (clean i (by omega))

theorem Out.reserveOld (out : Out mode t (args t b (cursor s) xs.length (left+1)) q s M v)
    (state : Ready t old step (left+1) xs s) :
    let a := args t b (cursor s) xs.length (left+1)
    TreeAppend.Reserve (job mode t a q s.pc M) (edge t a) xs left v.mem := by
  intro a
  have bound : t.base+xs.length*t.n+t.cap*t.n ≤ cursor s := state.room_for.trans state.low
  refine ⟨state.control.high,rfl,rfl,?_,?_⟩
  · rw [floorEq]
    exact bound.trans ((TreeHead.Cached.grow a t.d t.r).trans (free_bounds mode t a c).1)
  · intro i
    have hi := state.high
    have idx := i.isLt.trans_eq (AppendRoots.cw_size xs)
    change v.mem (t.base+i.val) = _
    have lt : t.base+i.val < cursor s := by omega
    exact (out.earlier _ (by omega) lt).trans (state.control.words i)

theorem appended (before : t.base ≤ cursor s)
    (out : Out mode t (args t b (cursor s) xs.length (left+1)) q s M v)
    (ret : TreeAppend.Ret (job mode t (args t b (cursor s) xs.length (left+1)) q s.pc M)
      (edge t (args t b (cursor s) xs.length (left+1))) xs left v ys z) :
    z.pc = s.pc + (code mode s.pc).length ∧ Turn t (reserve t q) left xs s ys z := by
  let a := args t b (cursor s) xs.length (left+1)
  have low := (TreeHead.Cached.grow a t.d t.r).trans (free_bounds mode t a c).1
  have inner : cursor s ≤ (tables mode t a c).free := low
  have small := ret.lower
  have upper := ret.cursor.2
  have limit : (job mode t a q s.pc M).dst ≤ cursor z :=
    (Nat.le_add_right ..).trans small
  rw [dest_eq] at limit upper
  obtain ⟨d,r,j,k,B,_,_,_,_,_,ptr⟩ := ret.loop
  refine ⟨by rw [ret.pc,out.pc,length,Nat.add_assoc],ret.live,⟨d,r,j,k,B,ptr⟩,ret.controller,
    ⟨?_,?_⟩,ret.clean,ret.capacity,?_,?_⟩
  · exact fun i hi lt => (ret.protect hi lt).trans (out.rest i hi lt)
  · intro i hi lt
    have h : t.base ≤ AppendRoots.cursor (edge t a).acc xs := Nat.le_add_right ..
    exact (ret.kept.earlier _ hi (lt.trans_le h)).trans (out.earlier _ hi (lt.trans_le before))
  · change (tables mode t a c).free + q.reader.count + t.n ≤ cursor z at limit
    omega
  · have room := (free_bounds mode t a c).2
    rw [MatrixDraw.Params.next_eq] at room
    change cursor z ≤ (tables mode t a c).free + q.reader.count+t.n +
      (t.k+t.cap+1)*TreeAppend.cellRate t.n t.j at upper
    change (tables mode t a c).free ≤ cursor s + 2*(15*t.d*t.r) + t.n*t.n + t.n +
      c*(2+2*t.n) at room
    unfold reserve
    omega

#print axioms code
#print axioms Out.entry
#print axioms Out.reserveOld
#print axioms appended
end CVPRelease.FreshForest
