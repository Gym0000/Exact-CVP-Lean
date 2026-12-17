import ExactCVP.ReleaseEmptyTreeReserve

/-! # Physical preparation of the zero table and the online header -/

namespace CVPRelease.EmptyTree
open LinftySVP.Algorithm (Memory Program State run run_add bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP CVP.BinaryFiber CVP.IntegerAveraging
open FlagImage (Stage Local)
open CVPRelease.Flow (Exit Segment)
open Guest (Clean)

variable {a : Args} {M : a.Matrix} {m v u : Memory} {q : ℕ}

namespace Args
variable (a : Args)
open RouteKeysRAM.Table (bitCount)

/-- Only bit lengths of the old counters occur. -/
def width := bitCount a.d + bitCount a.r + bitCount a.j + bitCount a.u +
  bitCount a.old + bitCount a.base + bitCount a.left + bitCount a.n +
  bitCount a.draw.next + bitCount a.stop

def window : Window := ⟨258,258+a.stop+a.n+a.u,a.width,by decide⟩

end Args

structure Saved (a : Args) (m : Memory) : Prop where
  old : m 40 = a.old
  base : m 41 = a.base
  left : m 42 = a.left
  d : m 43 = a.d
  r : m 44 = a.r
  j : m 226 = a.j
  u : m 230 = a.u

structure Drawn (a : Args) (M : a.Matrix) (m : Memory) : Prop where
  resident : MatrixDraw.Resident a.draw M m
  saved : Saved a m
  stride : m 25 = a.n
  quota : m 116 = a.B
  clean : Clean a.draw.next m

/-- After restoration all three controller words have their caller values.
The retained matrix and the zero table are the two online input arrays. -/
structure Ready (a : Args) (M : a.Matrix) (m : Memory) : Prop where
  input : RouteBatch.Input (a.batch M) m
  saved : Saved a m
  old : m 117 = a.old
  base : m 118 = a.base
  left : m 119 = a.left
  clean : Clean a.stop m

theorem Saved.keep (s : Saved a m)
    (fr : ∀ q, (40 ≤ q ∧ q ≤ 44) ∨ q = 226 ∨ q = 230 → v q = m q) :
    Saved a v :=
  ⟨(fr 40 (by decide)).trans s.old,(fr 41 (by decide)).trans s.base,
    (fr 42 (by decide)).trans s.left,(fr 43 (by decide)).trans s.d,
    (fr 44 (by decide)).trans s.r,(fr 226 (by decide)).trans s.j,(fr 230 (by decide)).trans s.u⟩

theorem save_valid : Transfers.valid save := by
  simp [Transfers.valid,Transfers.src,Transfers.dest,save]

theorem args_valid : Transfers.valid args := by
  simp [Transfers.valid,Transfers.src,Transfers.dest,args]

theorem install_valid : Transfers.valid install := by
  simp [Transfers.valid,Transfers.src,Transfers.dest,install]

theorem restart_valid : Transfers.valid restart := by
  simp [Transfers.valid,Transfers.src,Transfers.dest,restart]

theorem Input.bound (h : Input a m) : Transfers.bounded save a.width m := by
  simp [Transfers.bounded,save,Transfers.read,Transfers.src]
  simp only [h.stored,h.ptr,h.remaining,
    h.dim,h.cols,h.level,h.count,Setup.bits_nat,Args.width,RouteKeysRAM.Table.bitCount_eq]
  omega

theorem Drawn.bound (h : Drawn a M m) : Transfers.bounded args a.width m := by
  simp [Transfers.bounded,args,Transfers.read,Transfers.src]
  simp only [h.stride,h.resident.pointers.free,
    Setup.bits_nat,Args.width,RouteKeysRAM.Table.bitCount_eq]
  omega

theorem Saved.bound (s : Saved a m) (src : m 227 = a.draw.next) (free : m 219 = a.stop) :
    Transfers.bounded install a.width m := by
  simp [Transfers.bounded,install,Transfers.read,Transfers.src]
  simp only [s.old,s.base,s.left,
    s.d,s.r,s.j,s.u,src,free,Setup.bits_nat,Args.width,RouteKeysRAM.Table.bitCount_eq]
  omega

theorem transfer {xs : List Transfers.Link} (valid : Transfers.valid xs)
    (bound : Transfers.bounded xs a.width m) :
    ∃ v, Edge.ExactRun a.window (move xs) m v (xs.length+1) (Transfers.touched xs) ∧
      Transfers.loaded xs m v := by
  obtain ⟨v,e,r⟩ := Transfers.prepare valid bound
  exact ⟨v,PeelRAM.widen (e.exactRun (by simp [Transfers.ops]))
    (by change 258 ≤ 258+a.stop+a.n+a.u; omega) le_rfl,r⟩

theorem save_exact (h : Input a m) :
    ∃ v, Edge.ExactRun a.window (move save) m v 8 (Transfers.touched save) ∧
      MatrixDraw.Input a.draw v ∧ Saved a v := by
  obtain ⟨v,e,r⟩ := transfer save_valid h.bound
  simp [Transfers.loaded,save,Transfers.read,Transfers.src,Transfers.dest,h.stored,h.ptr,
    h.remaining,h.dim,h.cols,h.level,h.count] at r
  refine ⟨v,e,⟨(e.frame 100 ?_).trans h.dim,(e.frame 101 ?_).trans h.cols,
    (e.frame 102 ?_).trans h.level,(e.frame 113 ?_).trans h.free⟩,
    ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2.1,r.2.2.2.2.2.2⟩⟩
  all_goals rw [mem_save]; decide

theorem after_draw (h : Input a m) (s : Saved a u)
    (first : SameOutside (Transfers.touched save) m u)
    (fr : SameOutside (MatrixDraw.writes a.draw) u v)
    (r : MatrixDraw.Resident a.draw M v) (stride : v 25 = a.n) : Drawn a M v := by
  have high : 265 ≤ a.draw.p := h.high
  have keep := first.union_trans fr
  refine ⟨r,s.keep (fun i hi => fr i (by rw [MatrixDraw.mem_writes]; omega)),stride,
    (keep 116 ?_).trans h.quota,fun i hi => (keep i ?_).trans (h.clean i (a.draw_ge.trans hi))⟩
  · rw [Finset.mem_union,mem_save,MatrixDraw.mem_writes]
    omega
  · have := a.draw_ge
    have := h.high
    rw [Finset.mem_union,mem_save,MatrixDraw.mem_writes]
    omega

def marks : Text := .seq (move args) reserve
def markWrites := Transfers.touched args ∪ registers

theorem mark_exact (hi : 265 ≤ a.p) (h : Drawn a M m) :
    ∃ u v, Edge.ExactRun a.window (move args) m u 3 (Transfers.touched args) ∧
      Edge.ExactRun a.window reserve u v 6 registers ∧
      Reserved a.draw.next a.n a.u v ∧
      Saved a v ∧ v 227 = a.draw.next := by
  have high := hi.trans a.draw_ge
  obtain ⟨u,e,r⟩ := transfer args_valid h.bound
  simp [Transfers.loaded,args,Transfers.read,Transfers.src,Transfers.dest,h.stride,
    h.resident.pointers.free] at r
  have count := (e.frame 230 (by rw [mem_args]; decide)).trans h.saved.u
  have z : ZeroMarks.Args a.draw.next a.n a.u (view u) := by
    constructor <;> simp [view,Finsupp.update_apply,r.1,r.2,count]
  have clean : Clean a.draw.next u := fun i b =>
    (e.frame i (by rw [mem_args]; omega)).trans (h.clean i b)
  obtain ⟨v,p,out⟩ := reserve_exact (by omega) z clean
  have keep := e.frame.union_trans p.frame
  refine ⟨u,v,e,PeelRAM.widen p ?_ (Nat.zero_le _),out,h.saved.keep ?_,
    (p.frame 227 (by decide)).trans r.2⟩
  · change a.stop+a.n+a.u ≤ 258+a.stop+a.n+a.u
    omega
  · intro i b
    apply keep
    simp only [Finset.mem_union,mem_args,registers,Finset.mem_insert,Finset.mem_singleton]
    omega

theorem bridge_exact (hi : 265 ≤ a.p) (h : Drawn a M m) :
    ∃ v, Edge.ExactRun a.window bridge m v 19 bridgeWrites ∧ Ready a M v ∧
      ∃ u, Reserved a.draw.next a.n a.u u ∧
        Edge.ExactRun a.window marks m u 9 markWrites ∧
        Edge.ExactRun a.window (move install) u v 10 (Transfers.touched install) := by
  obtain ⟨b,u,e,p,out,s,src⟩ := mark_exact hi h
  obtain ⟨v,t,r⟩ := transfer install_valid (s.bound src out.cursor)
  have free : u 219 = a.stop := out.cursor
  simp [Transfers.loaded,install,Transfers.read,Transfers.src,Transfers.dest,s.d,s.r,s.j,s.u,
    s.old,s.base,s.left,src,free] at r
  obtain ⟨d,r,j,k,base,endPtr,old,ptr,left⟩ := r
  have all : Edge.ExactRun a.window bridge m v 19 bridgeWrites :=
    LayerJoin.append e (LayerJoin.append p t)
  have kept (i : ℕ) (lo : 256 < i) : v i = m i :=
    all.frame i (by rw [mem_bridge]; omega)
  refine ⟨v,all,⟨⟨d,r,j,k,base,(all.frame 105 (by rw [mem_bridge]; decide)).trans
    h.resident.pointers.matrix,endPtr,(all.frame 116 (by rw [mem_bridge]; decide)).trans
    h.quota,?_,?_⟩,s.keep ?_,old,ptr,left,?_⟩,u,out,LayerJoin.append e p,t⟩
  · intro i l
    have ge := hi.trans a.draw_ge
    change v (a.draw.next+i.val*a.n+l.val) = 0
    exact (kept _ (by omega)).trans (h.clean _ (by omega))
  · intro i l
    have ge := hi.trans a.raw_ge
    exact (kept (a.draw.raw+i.val*a.r+l.val) (by omega)).trans (h.resident.raw i l)
  · intro i b
    exact t.frame i (by rw [mem_install]; omega)
  · intro i b
    have ge := hi.trans (a.draw_ge.trans a.stop_ge)
    exact (kept i (by omega)).trans (h.clean i (a.stop_ge.trans b))

theorem bridge_runs (hi : 265 ≤ a.p) (h : Drawn a M m) :
    Runs a.window bridge m 19 bridgeWrites (Ready a M) ∧ PrefixIn bridge m 19 bridgeWrites := by
  obtain ⟨v,e,r,_⟩ := bridge_exact hi h
  exact ⟨e.runs r,e.writes⟩

#print axioms marks
#print axioms save_exact
#print axioms bridge_runs
end CVPRelease.EmptyTree
