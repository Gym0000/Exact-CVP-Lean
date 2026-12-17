import ExactCVP.ReleaseTileBound
import ExactCVP.ReleaseIncumbent
import ExactCVP.ReleaseReturnMap

/-! # A stochastic rectangle visit with actual incumbent update -/
namespace CVPRelease.BlockVisit
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open CVP.Checks.AVW.Minimum CVP.Checks.AVW.Vectors
open CVPRelease.Flow
open FullTile (Locations)
open PhysicalTile (ht)
open Adaptive (Charge)

variable {a b c N d w : ℕ} {J : Split.IntInput a b c d} {g : Split.BlockId a b c N}
    {l : Locations} {H Z : Program} {T : ℕ → ℕ} {s u : State} {y : Exit (Option (Coord N))}
    {q : Option (TripleIndex a b c)} {bnd : Charge}

/-- The cursor and all pointers in the caller are data. Only the guest
program and the placement affect the image. -/
def code (pc : ℕ) (Z : Program) :=
  PhysicalTile.code pc Z ++ Incumbent.code (pc+(PhysicalTile.code pc Z).length)

theorem size (pc : ℕ) (Z : Program) : (code pc Z).length = 926+16*Z.length := by
  rw [code,List.length_append,Incumbent.code_length,PhysicalTile.size]; omega

def updateFee (J : Split.IntInput a b c d) (l : Locations) (N pc : ℕ) :=
  Incumbent.budget a b c d N l.x l.y l.z (Incumbent.rowWidth J) pc

def frontier (l : Locations) (J : Split.IntInput a b c d) (g : Split.BlockId a b c N) :=
  PhysicalTile.next l.pad N d (ht J g)

theorem pad_le (l : Locations) (J : Split.IntInput a b c d) (g : Split.BlockId a b c N) :
    l.pad ≤ frontier l J g := by
  have bound : l.pad ≤ FullTile.base l.pad N d :=
    (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  exact bound.trans ((Dock.base_le_dst ..).trans (Dock.dst_le_bank ..))

structure Start (l : Locations) (J : Split.IntInput a b c d) (g : Split.BlockId a b c N)
    (w : ℕ) (q : Option (TripleIndex a b c)) (s : State) : Prop where
  input : FullTile.Input l w J g s.mem
  args : Incumbent.Args d l.x l.y l.z g s.mem
  cached : Incumbent.Cached J q s.mem
  live : s.halted = false
  well : WellFormed s

def change (J : Split.IntInput a b c d) (pos : 0 < N) (g : Split.BlockId a b c N)
    (q : Option (TripleIndex a b c)) (o : Option (Coord N)) :=
  Split.prefer J.cost q ((J.search pos).candidate g o)

theorem staging (h : Start l J g w q s) (result : PhysicalTile.End Z s l J g bnd y) :
    Incumbent.Input J l.x l.y l.z g q y.value y.state.mem := by
  have stay (i : ℕ) (lo : 130 ≤ i) (hi : i ≤ 145) : y.state.mem i = s.mem i :=
    result.same _ (PhysicalTile.kept h.input.layout.high (by omega))
  have orig := result.original
  refine ⟨?_,⟨orig.xs,orig.ys,orig.zs⟩,result.result,?_⟩
  · obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩ := h.args
    constructor <;> apply Eq.trans (stay _ (by decide) (by decide)) <;> assumption
  · have old := h.cached
    cases q with
    | none => exact (stay _ (by decide) (by decide)).trans old
    | some val =>
      obtain ⟨a,b,c,d,e⟩ := old
      exact ⟨(stay _ (by decide) (by decide)).trans a,(stay _ (by decide) (by decide)).trans b,
        (stay _ (by decide) (by decide)).trans c,(stay _ (by decide) (by decide)).trans d,
        (stay _ (by decide) (by decide)).trans e⟩

structure Applied (l : Locations) (J : Split.IntInput a b c d) (g : Split.BlockId a b c N)
    (pos : 0 < N) (q : Option (TripleIndex a b c)) (y : Exit (Option (Coord N)))
    (u : State) (_ : Charge) : Prop where
  pc : u.pc = y.state.pc+75
  state : Incumbent.Input J l.x l.y l.z g (change J pos g q y.value) y.value u.mem

theorem apply_one (h : Start l J g w q s) (result : PhysicalTile.End Z s l J g bnd y)
    (site : Guest.Placed H s.pc (code s.pc Z)) :
    ∃ u cost, Adaptive.Move H Incumbent.writes
        (updateFee J l N (s.pc+(PhysicalTile.code s.pc Z).length)) y.state u cost ∧
      Applied l J g h.input.pos q y u cost := by
  have pl := Compile.placed_right (show Guest.Placed H s.pc
    (PhysicalTile.code s.pc Z ++ Incumbent.code (s.pc+(PhysicalTile.code s.pc Z).length)) from site)
  rw [← result.pc] at pl ⊢
  have loc := h.input.layout
  obtain ⟨_,_,v,_,_,pc,_,_,_,_,mv,_,_,out,_⟩ := Incumbent.execute h.input.pos
    ⟨loc.hx,loc.hy,loc.hz⟩ (staging h result) result.live pl
  exact ⟨v,_,⟨mv.path.enlarge (Incumbent.footprint_sub ..),mv.bound⟩,pc,out⟩

structure End (Z : Program) (s : State) (l : Locations) (J : Split.IntInput a b c d)
    (g : Split.BlockId a b c N) (pos : 0 < N) (q : Option (TripleIndex a b c)) (bill : Charge)
    (x : Exit (Option (Coord N))) : Prop where
  pc : x.state.pc = s.pc+(code s.pc Z).length
  live : x.state.halted = false
  well : WellFormed x.state
  original : FullTile.Original l J g x.state.mem
  state : Incumbent.Input J l.x l.y l.z g (change J pos g q x.value) x.value x.state.mem
  ptr : x.state.mem 220 = (frontier l J g:ℤ)
  clean : Guest.Clean (frontier l J g) x.state.mem
  control : ∀ i, 150 ≤ i → i ≤ 159 → x.state.mem i = s.mem i
  prior : ∀ i, 257 ≤ i → i < l.pad → x.state.mem i = s.mem i
  ticks : x.ticks ≤ bill.ticks
  clock : x.state.time ≤ s.time+bill.time
  peak : x.state.peak ≤ s.peak+2*bill.time


def total (J : Split.IntInput a b c d) (g : Split.BlockId a b c N) (l : Locations)
    (Z : Program) (T : ℕ → ℕ) (pc w : ℕ) :=
  Cycle.add (PhysicalTile.cap Z T pc a b c l.pad N d w (ht J g))
    (updateFee J l N (pc+(PhysicalTile.code pc Z).length))

theorem execute (calls : Signed.Calls Z T) (h : Start l J g w q s)
    (site : Guest.Placed H s.pc (code s.pc Z)) :
    let cap := total J g l Z T s.pc w
    let a := J.weights g
    ∃ μ : PMF (Exit (Option (Coord N))), Segment H s cap.ticks μ ∧
      μ.map Exit.value = Signed.law Z T h.input.pos a.ab a.bc a.ca ∧
      ∀ y ∈ μ.support, End Z s l J g h.input.pos q cap y := by
  intro cap a
  have call : Guest.Placed H s.pc (PhysicalTile.code s.pc Z) :=
    Compile.placed_left (show Guest.Placed H s.pc
      (PhysicalTile.code s.pc Z ++ Incumbent.code (s.pc+(PhysicalTile.code s.pc Z).length)) from site)
  obtain ⟨μ,sg,answer,_,all⟩ := PhysicalTile.physical calls h.input h.live h.well call
  obtain ⟨ν,done,law,ok⟩ := Flow.postprocess sg id (Applied l J g h.input.pos q)
    (fun y hy => apply_one h (all y hy) site)
  rw [PMF.map_id,answer] at law
  refine ⟨ν,done,law,?_⟩
  intro z hz
  obtain ⟨y,hy,d,mv,last,_,eq⟩ := ok z hz
  have ret := all y hy
  have mem := Incumbent.preserves mv.frame
  have high := h.input.layout.high
  have left := pad_le l J g
  have cost : z.state.time ≤ s.time + cap.time := by
    rw [mv.path.time]
    exact (Nat.add_le_add ret.cost mv.bound.2).trans_eq (Nat.add_assoc ..)
  have touched := peak_le_initial_plus_twice_elapsed H _ s _ h.well (done.physical z hz)
  refine ⟨?_,mv.path.live,mv.well ret.well,?_,?_,mem.2.2.2.1.trans ret.ptr,?_,?_,?_,
    done.bounded z hz,cost,touched.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left 2 (Nat.sub_le_iff_le_add'.mpr cost)) _)⟩
  · rw [last.pc,ret.pc,code,List.length_append,Incumbent.code_length,Nat.add_assoc]
  · exact ret.original.keep h.input.layout (fun i lo hi => mem.1 i lo (by omega))
      (fun i lo _ => mem.2.2.2.2.2 i lo)
  · rw [eq]; exact last.state
  · exact fun i hi => (mem.2.2.2.2.2 i (by omega)).trans (ret.clean i hi)
  · intro i lo hi
    exact (mem.2.1 i (by omega) (by omega)).trans (ret.same i
      (PhysicalTile.kept high (by omega)))
  · intro i lo hi
    exact (mem.2.2.2.2.2 i lo).trans (ret.same i (PhysicalTile.kept high (by omega)))

#print axioms code
#print axioms change
#print axioms execute
end CVPRelease.BlockVisit
