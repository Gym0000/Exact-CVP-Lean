import ExactCVP.ReleaseSmallDispatch
import ExactCVP.ReleaseTinyChoose

/-! # From a checked integer cache to the winning reduced coefficient row -/
namespace CVPRelease.SmallFinish
open LinftySVP.Algorithm (Program State WellFormed)
open FlagImage (Local)
open Tiny (Change leafCount)
open Spec (Basis Coeff)
open TinyScan (Ports base stop)
open TinyChoose (Scaled)
open GramCore (Column)
open Backsolve (Table)
open Edge (TableAt RowAt Fits FitsTable)
open Split (IntTable)

variable {m n L F w q x y : ℕ} {H : Program} {s z : State} {D : ℤ}
    {C : Table n} {b : Column n} {A : Basis m n} {t : Fin m → ℚ}
    {X : IntTable m n} {Y : Column m} {U : Change n} {p : Ports}

def program (pc : ℕ) := TinyScan.program pc ++ TinyChoose.program (pc+102)

theorem length (pc : ℕ) : (program pc).length = 173 := by
  rw [program,List.length_append,TinyScan.length,TinyChoose.length]

structure Stored (L q : ℕ) (U : Change n) (s : State) : Prop where
  nreg : s.mem 240 = (n:ℤ)
  wire : s.mem 242 = (L:ℤ)
  ptr : s.mem 245 = (q:ℤ)
  high : 258 ≤ q
  coeff : TableAt s.mem q U

structure Input (L q x y w : ℕ) (p : Ports) (A : Basis m n) (t : Fin m → ℚ)
    (C : Table n) (b : Column n) (D : ℤ) (X : IntTable m n) (Y : Column m)
    (U : Change n) (s : State) : Prop where
  memory : Stored L q U s
  rows : s.mem 241 = (m:ℤ)
  src : s.mem 250 = (x:ℤ)
  target : s.mem 251 = (y:ℤ)
  array : TableAt s.mem x X
  rhs : RowAt s.mem y Y
  caller : q+n*n ≤ p.free
  yHigh : 258 ≤ y
  yEnd : y+m ≤ x
  xEnd : x+m*n ≤ p.free
  scaled : Scaled A t X Y D
  small : FitsTable w X
  targetFit : Fits w Y
  cache : Backsolve.Target C b A t
  lay : TinyScan.Separate p n
  input : TinyScan.Input p C b s.mem
  width : TinyScan.Fits w C b
  live : s.halted = false
  well : WellFormed s

/-- The exact sequence delivered by the dynamic digit loop. -/
theorem ordered (target : Backsolve.Target C b A t) :
    TinyChoose.Ordered A t (TinyScan.candidates C b) := by
  have eq : TinyScan.candidates C b = TinyChoose.rows A t := by
    funext i
    exact Backsolve.leaf target i.isLt
  rw [eq]; exact TinyChoose.rows_ordered A t

def width (n w : ℕ) := w + n * Backsolve.step n (TinyScan.payload n w)

def cost (p : Ports) (m n w pc : ℕ) :=
  TinyScan.ticks n + TinyScan.charge p n w (pc+102) +
    (TinyChoose.budget m n (leafCount n) + leafCount n *
      TinyChoose.perLeaf m n (width n w) (stop p n).size (pc+102).size)

theorem execute (h : Input L q x y w p A t C b D X Y U s)
    (limit : (stop p n + leafCount n).size ≤ F)
    (site : Guest.Placed H s.pc (program s.pc)) :
    ∃ z, Local H s z (cost p m n w s.pc) ∧ z.pc = s.pc+173 ∧
      SearchFork.Output L F U (MixedRadix.best A t (Tiny.table A)) z := by
  unfold program at site
  obtain ⟨u,call⟩ := TinyScan.execution h.lay h.input h.width h.live (Compile.placed_left site)
  obtain ⟨run,_,_,time⟩ := call.paid
  have path : u ∈ (LinftySVP.Algorithm.run H (TinyScan.ticks n) s).support := by rw [run];simp
  obtain ⟨_,_,keep,below,_⟩ := call.protected h.lay h.input _ le_rfl _ path
  have upper := h.xEnd
  have left := h.yHigh
  have right := h.yEnd
  have xh : 258 ≤ x := by omega
  have coeffEnd : base p n + leafCount n*n = stop p n := rfl
  have pLow : p.free ≤ base p n := Nat.le_add_right ..
  have dest : p.free ≤ stop p n := pLow.trans ((Nat.le_add_right ..).trans coeffEnd.le)
  have layout : TinyChoose.Layout x y (base p n) (stop p n) m n (leafCount n) :=
    ⟨xh,left,by omega,.inr right,.inl (by omega),.inl (by omega),by omega,by omega,coeffEnd.le⟩
  have data : TinyChoose.Handoff x y (base p n) (stop p n) X Y (TinyScan.candidates C b) u.mem :=
    ⟨⟨(keep 240 le_rfl (by decide)).trans h.memory.nreg,
      (keep 241 (by decide) (by decide)).trans h.rows,
      (keep 250 (by decide) (by decide)).trans h.src,
      (keep 251 (by decide) (by decide)).trans h.target,
      call.out.table.args.coeff,call.out.table.args.count,call.out.table.args.dest⟩,
      FlagBank.table h.array xh h.xEnd (fun j l r => below j (by omega) r),
      fun i => (below _ (by omega) (by omega)).trans (h.rhs i),call.out.table.zs⟩
  have fit : TinyChoose.measured u.mem x y (base p n) m n (leafCount n) ≤ width n w :=
    data.width_iff.mpr ⟨fun j k => (h.small j k).trans (Nat.le_add_right ..),
      fun j => (h.targetFit j).trans (Nat.le_add_right ..),
      fun j k => (call.out.fit j k).trans (Nat.le_add_left ..)⟩
  have next := Compile.placed_right site
  rw [TinyScan.length,← call.next] at next
  have order := ordered h.cache
  obtain ⟨z,ret,_,ans,_,_,price⟩ := TinyChoose.from_memory h.scaled order layout
    data call.live next
  have bill := price.trans (Nat.add_le_add_left (TinyChoose.charge_le order _ _ fit) _)
  rw [call.next] at bill
  have first : Local H s u (TinyScan.ticks n + TinyScan.charge p n w (s.pc+102)) :=
    ⟨⟨_,Nat.le_add_right ..,run⟩,time.trans (Nat.add_le_add_left (Nat.le_add_left ..) _),call.live⟩
  have last : Local H u z (TinyChoose.budget m n (leafCount n) + leafCount n *
      TinyChoose.perLeaf m n (width n w) (stop p n).size (s.pc+102).size) :=
    ⟨⟨_,ret.budget.trans (Nat.le_add_right ..),ret.run_eq⟩,
      bill.trans (Nat.add_le_add_left (Nat.le_add_left ..) _),ret.live⟩
  have all := first.join last
  have carry (j : ℕ) (lo : 240 ≤ j) (hi : j ≤ 255) : z.mem j = s.mem j :=
    (ans.keep.caller j lo hi).trans (keep j lo hi)
  let src := base p n + TinyChoose.index A t * n
  have endAt : src+n ≤ stop p n := (Nat.add_assoc ..).le.trans
    ((Nat.add_le_add_left (Edge.row_end (⟨_,TinyChoose.index_lt A t⟩ : Fin (leafCount n)) n) _).trans
      coeffEnd.le)
  have old := h.caller
  have top := h.memory.high
  have frame : FlagBank.Before p.free s.mem z.mem :=
    fun j lo hi => (ans.keep.below j (by omega) (hi.trans_le dest)).trans (below j (by omega) hi)
  have point := ans.selected
  rw [ans.ptr,Int.toNat_natCast] at point
  exact ⟨z,all,by rw [ret.next,call.next],all.live,all.well h.well,q,src,stop p n+leafCount n,
    top,by unfold src;omega,by omega,by omega,limit,
    (carry 240 le_rfl (by decide)).trans h.memory.nreg,
    (carry 242 (by decide) (by decide)).trans h.memory.wire,
    (carry 245 (by decide) (by decide)).trans h.memory.ptr,
    ans.ptr,ans.free,FlagBank.table h.memory.coeff top old frame,point⟩

#print axioms program
#print axioms execute
end CVPRelease.SmallFinish
