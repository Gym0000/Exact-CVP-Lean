import ExactCVP.ReleaseForestRun
import ExactCVP.ReleaseEmptyTree

/-! # Iteration is still randomized when the child table is empty -/
namespace CVPRelease.VacantForest
open LinftySVP.Algorithm (Program State Memory)
open ForestLoop (Batch Header Frame AtPC Ready Turn Single cursor)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open GDD.Prob (iidList)

def args (t : Batch) (p used left : ℕ) : EmptyTree.Args :=
  ⟨t.d,t.r,t.j,t.k,p,t.cap,used,t.base,left⟩

def reserve (t : Batch) :=
  2*(15*t.d*t.r) + t.n*t.n + t.n + t.k*t.n +
  Front.recordBits 0 (Front.groupBits t.j) t.j*t.k + t.k + t.k +
  (t.j+1)*t.n + 2*t.k*(t.n+10) + t.cap*(t.n+4)

noncomputable def law (t : Batch) := (args t 0 0 0).rootLaw

/-- A finite maximum in the bound, not a table consulted by the machine. -/
def bound (t : Batch) (L pc : ℕ) :=
  (Finset.range (t.last (reserve t)+1)).sup fun f =>
    (Finset.range (t.slots+1)).sup fun used =>
      (Finset.range (t.count+1)).sup fun left => (args t f used left).charge L pc

variable {t : Batch} {s v z : State} {m : Memory} {xs : List t.Row}
    {P : Program} {f used left pc : ℕ}

theorem next (t : Batch) (p used left : ℕ) (x : (args t p used left).Label) :
    (args t p used left).next x ≤ p + reserve t := by
  let a := args t p used left
  have b := PeelRAM.free_le (a.source x) a.B
  change a.next x ≤ a.stop + Front.recordBits 0 (Front.groupBits a.j) a.j * a.u +
    a.u + a.u + (a.j+1)*a.n + 2*a.u*(a.n+10) + a.B*(a.n+4) at b
  apply b.trans
  rw [EmptyTree.Args.stop,ZeroMarks.stop,MatrixDraw.Params.next_eq]
  unfold reserve
  simp only [args,EmptyTree.Args.n,MatrixDraw.Params.area,
    MatrixDraw.Params.rows,MatrixDraw.Params.cells,MatrixDraw.Params.n,Batch.n,a]
  omega

theorem raw (h : Ready t m (reserve t) (left+1) xs s) (empty : m 150 = 0) :
    EmptyTree.Input (args t (cursor s) xs.length (left+1)) s.mem ∧
    EmptyTree.Room (args t (cursor s) xs.length (left+1)) xs s.mem := by
  have e := (h.frame.fixed 150 (by decide) (by decide)).trans empty
  have c := h.control
  have r := h.header
  refine ⟨⟨r.dim,r.cols,r.level,r.arrivals,r.free,r.limit,c.stored,c.ptr,c.remaining,e,
    h.positive,h.clean⟩,EmptyTree.Room.of_quota (Nat.succ_pos _) c.high rfl c.words ?_⟩
  change t.base+(xs.length+t.cap)*t.n ≤ cursor s
  rw [Nat.add_mul,← Nat.add_assoc]
  exact h.room_for.trans h.low

theorem charge (h : Ready t m (reserve t) (left+1) xs s) (L pc : ℕ) :
    (args t (cursor s) xs.length (left+1)).charge L pc ≤ bound t L pc := by
  have le : xs.length ≤ t.slots := Nat.le_of_add_right_le h.room
  unfold bound
  refine le_trans ?_ (Finset.le_sup (f:=fun f => (Finset.range (t.slots+1)).sup fun used =>
    (Finset.range (t.count+1)).sup fun left => (args t f used left).charge L pc)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h.upper)))
  refine le_trans ?_ (Finset.le_sup (f:=fun used =>
    (Finset.range (t.count+1)).sup fun left => (args t (cursor s) used left).charge L pc)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le le)))
  exact Finset.le_sup (f:=fun left => (args t (cursor s) xs.length left).charge L pc)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h.count))

theorem more (h : Ready t m (reserve t) (left+1) xs s)
    {x : (args t (cursor s) xs.length (left+1)).Label}
    (out : EmptyTree.Returned (args t (cursor s) xs.length (left+1)) xs s x z) :
    Turn t (reserve t) left xs s ((args t (cursor s) xs.length (left+1)).roots x) z := by
  let a := args t (cursor s) xs.length (left+1)
  have old := out.kept h.positive
  have input := out.input
  have ptr : z.mem 113 = (a.next x:ℤ) := input.free
  have new : cursor z = a.next x := by rw [cursor,ptr,Int.toNat_natCast]
  refine ⟨out.live,⟨input.dim,input.cols,input.level,input.count,input.quota,new.symm ▸ ptr⟩,
    out.controller,⟨fun i lo hi => old.1 i lo (by omega),?_⟩,?_,a.cap x,?_,?_⟩
  · intro i hi lt
    have small : t.base ≤ cursor s := (Nat.le_add_right ..).trans h.low
    have low : t.base ≤ a.dst := Nat.le_add_right ..
    exact old.2.2.1 _ hi (lt.trans_le small) (.inl (lt.trans_le low))
  · rw [new]; exact input.clean
  · rw [new]; exact a.next_ge x
  · rw [new]; exact next t (cursor s) xs.length (left+1) x

theorem single (P : Program) (t : Batch) (m : Memory) (pc : ℕ) (empty : m 150 = 0) :
    Single P t m (reserve t) (bound t P.length (pc+2)) pc EmptyTree.code (law t) := by
  intro left xs s atPC site
  obtain ⟨loc,h⟩ := atPC
  rw [← loc] at site
  obtain ⟨input,room⟩ := raw h empty
  obtain ⟨μ,run,_⟩ := EmptyTree.release input room h.live site
  let a := args t (cursor s) xs.length (left+1)
  have paid := SearchFork.weaken run (charge h P.length s.pc)
  rw [loc] at paid
  refine ⟨_,paid.segment.map a.roots,?_,?_⟩
  · change (μ.map fun y => Exit.mk (a.roots y.value) y.state y.ticks).map Exit.value = a.rootLaw
    rw [PMF.map_comp,← a.roots_law,← paid.law,PMF.map_comp]
    rfl
  · intro y hy
    obtain ⟨e,he,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    obtain ⟨out,cost⟩ := paid.post e he
    refine ⟨⟨?_,more h out⟩,cost⟩
    change e.state.pc = _
    rw [out.pc,loc,ForestLoop.endPC,EmptyTree.length]

#print axioms reserve
#print axioms next
#print axioms charge
#print axioms more
#print axioms single
end CVPRelease.VacantForest
