import ExactCVP.ReleaseEmptyTreeOnline

/-! # Simultaneous physical observations of the sampled objects and signed result -/

namespace CVPRelease.EmptyTree
open LinftySVP.Algorithm (Memory Program State run run_add bits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP CVP.BinaryFiber CVP.IntegerAveraging
open FlagImage (Stage Local)
open CVPRelease.Flow (Exit Segment)
open Guest (Clean)

variable {a : Args} {x : a.Label} {m w : Memory} {P : Program} {s z : State}
  {v : a.Matrix → State} {out final : a.Label → State} {delay : a.Label → ℕ}

/-- Observations use the original input geometry and the actual returned
words. In particular 105, 110 and 212 are read from this memory. -/
def decode (a : Args) (m : Memory) : a.Label :=
  (MatrixDraw.readWords a.d a.r m,fun i => decide (m (a.stop+i.val) = 2))

def readPaths (a : Args) (m : Memory) :=
  List.ofFn fun i : Fin a.u => (m (a.pathBase+i.val)).toNat

def observe (a : Args) (m : Memory) :=
  (MatrixDraw.readWords a.d a.r m,readPaths a m,PeelRAM.readback a.n m)

/-- This part of the result survives both the collector and restart. -/
structure Data (a : Args) (x : a.Label) (m : Memory) : Prop where
  dim : m 100 = a.d
  cols : m 101 = a.r
  j : m 226 = a.j
  u : m 230 = a.u
  ptr : m 105 = a.draw.raw
  matrix : ∀ (i : Fin (15*a.d)) (l : Fin a.r),
    m (a.draw.raw+i.val*a.r+l.val) = ((x.1 i l).val : ℤ)
  rows : WordsAt m a.draw.next (cw (ZeroMarks.zeros a.n a.u))
  tape : TapeRAM.Resident m a.stop x.2
  routes : Pilot.B.KeysAt m a.pathBase ((a.batch x.1).route x.2)
  total : m 116 = a.B
  dest : m 110 = PeelRAM.dest (a.source x) a.B
  count : m 212 = (a.roots x).length
  debit : m 204 = ((a.B-(a.roots x).length : ℕ) : ℤ)
  words : WordsAt m (PeelRAM.dest (a.source x) a.B) (cw (a.roots x))
  free : m 115 = a.next x
  clean : Clean (a.next x) m

namespace Data
variable (d : Data a x m)
include d

theorem label : decode a m = x := by
  refine Prod.ext ?_ ?_
  · ext i k
    change Front.bit (decide (m ((m 105).toNat+i.val*a.r+k.val) = 1)) = _
    rw [d.ptr,Int.toNat_natCast,d.matrix]
    exact (show ∀ y : Fin 2, Front.bit (decide ((y.val : ℤ) = 1)) = y from by
      intro y; fin_cases y <;> rfl) (x.1 i k)
  · funext i
    change decide (m (a.stop+i.val) = 2) = x.2 i
    rw [d.tape]
    cases x.2 i <;> decide

theorem paths : readPaths a m = a.paths x.2 := by
  have eq : a.paths x.2 = List.ofFn ((a.batch x.1).route x.2) :=
    ((a.batch x.1).route_order x.2).symm
  rw [eq]
  exact congrArg List.ofFn (funext fun i => (congrArg Int.toNat (d.routes i)).trans
    (Int.toNat_natCast _))

theorem roots : PeelRAM.readback a.n m = a.roots x := by
  rw [PeelRAM.readback,d.count,d.dest,Int.toNat_natCast,Int.toNat_natCast]
  have eq : Edge.tableView m (PeelRAM.dest (a.source x) a.B) (a.roots x).length a.n =
      (a.roots x).get := funext fun i => funext ((PeelRAM.words_iff .. |>.mp d.words) i)
  rw [eq]
  exact List.ofFn_get _

theorem observed : observe a m = (x.1,a.paths x.2,
    SplitPaths.collect x.1 a.j a.B (ZeroMarks.zeros a.n a.u) (a.paths x.2)) := by
  rw [observe,d.paths,d.roots,← a.collect x]
  have eq : MatrixDraw.readWords a.d a.r m = x.1 := congrArg Prod.fst d.label
  rw [eq]

theorem keep
    (regs : ∀ q, 100 ≤ q → q ≤ 230 → q ≠ 102 → q ≠ 103 → q ≠ 113 → q ≠ 117 → q ≠ 119 →
      w q = m q) (heap : ∀ q, a.p ≤ q → w q = m q) : Data a x w := by
  have p := a.raw_ge
  have start := a.draw_ge
  have mark := start.trans a.stop_ge
  have path : a.p ≤ a.pathBase := mark.trans (Nat.le_add_right ..)
  have dst := (a.below x).free.trans (AppendRoots.bounds (a.source x) a.B).1
  refine ⟨?_,?_,?_,?_,?_,fun i l => (heap _ (by omega)).trans (d.matrix i l),
    fun i => (heap _ (by omega)).trans (d.rows i),fun i => (heap _ (by omega)).trans (d.tape i),
    fun i => (heap _ (by omega)).trans (d.routes i),?_,?_,?_,?_,
    fun i => (heap _ (by omega)).trans (d.words i),?_,
    fun i hi => (heap _ ((a.next_ge x).trans hi)).trans (d.clean i hi)⟩
  all_goals rw [regs _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  exact d.dim
  exact d.cols
  exact d.j
  exact d.u
  exact d.ptr
  exact d.total
  exact d.dest
  exact d.count
  exact d.debit
  exact d.free

end Data

/-- The earliest complete return. No room for an append and no positivity
of the remaining counter are needed here. -/
structure Peeled (a : Args) (s : State) (x : a.Label) (z : State) : Prop where
  pc : z.pc = s.pc+1167
  live : z.halted = false
  output : PeelRAM.Output (a.source x) a.B z.mem
  data : Data a x z.mem
  old : z.mem 117 = a.old
  base : z.mem 118 = a.base
  left : z.mem 119 = a.left
  frame : SameOutside (treeWrites a x) s.mem z.mem

namespace Execution
variable (r : Execution P s a v out final delay)
include r

theorem data (x : a.Label) : Data a x (final x).mem := by
  have h := r.start.input
  have hi := h.high
  have ready := r.start.ready x.1
  have input := ready.input
  have fr : SameOutside (routeWrites a x) (v x.1).mem (final x).mem :=
    (r.online x.1).frame x.2
  have scalar (q : ℕ) (b : q = 100 ∨ q = 101 ∨ q = 105) :=
    fr q (route_fixed hi (by omega))
  have high := hi.trans a.draw_ge
  have valid := a.valid hi x.1
  obtain ⟨tape,routes⟩ := (r.online x.1).stored valid x.2
  have o := (r.peel x).returned.value
  refine ⟨(scalar 100 (by decide)).trans input.dim,(scalar 101 (by decide)).trans input.cols,
    (fr 226 (route_quiet hi (by unfold Quiet; decide))).trans ready.saved.j,
    (fr 230 (route_quiet hi (by unfold Quiet; decide))).trans ready.saved.u,
    (scalar 105 (by decide)).trans input.mat,?_,?_,tape,routes,
    o.total,o.base,o.count,o.left,o.words,o.free,?_⟩
  · intro i l
    have low := hi.trans a.raw_ge
    have last : a.draw.raw+15*a.d*a.r ≤ a.stop := a.stop_ge
    have lt := Edge.flat_bound i l
    exact (fr _ (route_high (by omega) (.inl (by omega)))).trans (input.matrix i l)
  · rw [PeelRAM.words_iff]
    intro i l
    have ih : i.val < a.u := by simpa only [ZeroMarks.zeros_length] using i.isLt
    have lt : i.val*a.n+l.val < a.u*a.n := Edge.flat_bound (⟨i.val,ih⟩ : Fin a.u) l
    have zero : (ZeroMarks.zeros a.n a.u).get i = 0 :=
      (List.mem_replicate.mp (List.get_mem _ i)).2
    rw [zero]
    change (final x).mem (a.draw.next+i.val*a.n+l.val) = 0
    have stop : a.stop = a.draw.next+a.u*a.n := rfl
    exact (fr _ (route_high (by omega) (.inl (by omega)))).trans (input.coeff ⟨i.val,ih⟩ l)
  · intro i b
    have ge := (a.next_ge x).trans b
    exact (r.frame x i (tree_high (by omega) (.inr b))).trans (h.clean i ge)

theorem peeled (x : a.Label) : Peeled a s x (final x) := by
  have ready := r.start.ready x.1
  have fr : SameOutside (routeWrites a x) (v x.1).mem (final x).mem :=
    (r.online x.1).frame x.2
  exact ⟨r.pc x,r.live x,(r.peel x).returned.value,r.data x,
    (fr 117 (route_fixed r.start.input.high (by decide))).trans ready.old,
    (fr 118 (route_fixed r.start.input.high (by decide))).trans ready.base,
    (fr 119 (route_fixed r.start.input.high (by decide))).trans ready.left,r.frame x⟩

end Execution

#print axioms decode
#print axioms readPaths
#print axioms Data.observed
#print axioms Execution.peeled
end CVPRelease.EmptyTree
