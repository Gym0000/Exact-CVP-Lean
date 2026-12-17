import ExactCVP.ReleaseRunFilter

/-! # Feeding both real scans from the surviving flag and movement state -/
namespace CVPRelease.Positions
open LinftySVP.Algorithm (Memory State Program)
open CVP.Parameters (Cost HasRate Schedule hot cold Fits)
open Spec (Basis Coeff cvpBits)
open Greedy (replay Tapes)
open FlagImage (Local)
open FlagLayout (Bases)
open RawCache (base dest)
open BasisGrid (gridBase)
open FilterWidths (top grid)
open GridSwitch (listAt upperBase next)

variable {m n b f : ℕ} {A : Basis m n} {x : Tapes n} {t : Fin m → ℚ} {a : Bases}
    {s v z : State} {c : Schedule} {us : List (Coeff n)} {P S : Program} {U : Cost}

theorem grid_end (r : GridInput.Input c A t x us a f s) :
    gridBase a m n + 2*(grid A x).length ≤ f := by
  rw [grid,GridRAM.output_length]
  have low : CanonGate.start A x a ≤ CountGate.output A x a := by
    rw [CountGate.output,CanonRows.next_eq]; exact Nat.le_add_right ..
  exact low.trans ((Nat.le_add_right ..).trans r.room)

theorem before (r : RunArgs.StateAt c A t x us s) :
    ∃ a f, GridFilter.Source (base f m n) (top A t x) (gridBase a m n) (grid A x) s.mem ∧
      GridFilter.Layout (base f m n) (gridBase a m n) (dest f m n) n (grid A x).length ∧
      s.mem 110 = (gridBase a m n:ℤ) ∧ s.mem 111 = ((grid A x).length:ℤ) ∧
      s.mem 212 = (dest f m n:ℤ) ∧ Guest.Clean (dest f m n) s.mem ∧
      (dest f m n).size ≤ AfterStream.limit c n (cvpBits A t).length := by
  obtain ⟨a,f,v,u,initial,step,data⟩ := r.previous
  have high := BasisGrid.grid_high initial.layout
  have height := grid_end initial
  have bound : gridBase a m n ≤ f := (Nat.le_add_right ..).trans height
  have post : f ≤ base f m n := Nat.le_add_right ..
  have top : base f m n ≤ dest f m n := Nat.le_add_right ..
  have ac : 257 ≤ base f m n := by omega
  have lo : 258 ≤ dest f m n := by omega
  have old (i : ℕ) (hi : 258 ≤ i) (lt : i < f) : s.mem i = v.mem i :=
    (data.unchanged i (by omega)).trans (step.old i hi lt)
  have pc : s.mem 110 = (gridBase a m n:ℤ) :=
    (data.frame 110 (by decide)).trans
      ((step.saved _ (by unfold MoveBank.tracked;decide)).trans initial.gridPtr)
  have sz : s.mem 111 = ((grid A x).length:ℤ) := by
    rw [grid,GridRAM.output_length]
    exact (data.frame 111 (by decide)).trans
      ((step.saved _ (by unfold MoveBank.tracked;decide)).trans initial.gridLength)
  refine ⟨a,f,⟨(data.frame 205 (by decide)).trans step.rank,(data.frame 210 (by decide)).trans step.start,
    TinyFront.materialized_keep ac step.cells data.unchanged,?_⟩,
    ⟨ac,by omega,le_rfl,by omega⟩,pc,sz,(data.frame 212 (by decide)).trans step.pointer,
    fun i hi => (data.unchanged i (by omega)).trans (step.clean i hi),step.bound⟩
  intro i
  have idx := i.isLt.trans_eq (GridRAM.pack_length _)
  exact (old _ (by omega) (by omega)).trans (initial.grid i)

def firstList (v : Memory) :=
  (List.range (v 132).toNat).map (GridRAM.pairValue v (v 131).toNat)

def secondList (v : Memory) :=
  (List.range (v 115).toNat).map (GridRAM.pairValue v (v 119).toNat)

theorem read {H : ℕ} (r : GridSwitch.Stored c A H b s z) :
    firstList z.mem = GridSolve.positions A (cold c n) ∧
    secondList z.mem = GridSolve.positions A (hot c n) := by
  rw [firstList,secondList,r.coldBase,r.coldCount,r.hotBase,r.hotCount]
  simp only [Int.toNat_natCast]
  exact ⟨GridFilter.read_grid r.coldWords,GridFilter.read_grid r.hotWords⟩

structure Ready (c : Schedule) (A : Basis m n) (t : Fin m → ℚ) (x : Tapes n)
    (us : List (Coeff n)) (z : State) : Prop where
  previous : ∃ (s : State) (b : ℕ), RunArgs.StateAt c A t x us s ∧ s.mem 212 = (b:ℤ) ∧
    GridSwitch.Stored c (replay A x n).basis (GridArgs.height (replay A x n).basis) b s z
  live : z.halted = false
  well : LinftySVP.Algorithm.WellFormed z
  low : firstList z.mem = GridSolve.positions (replay A x n).basis (cold c n)
  high : secondList z.mem = GridSolve.positions (replay A x n).basis (hot c n)
  clean : Guest.Clean (z.mem 212).toNat z.mem
  bound : (z.mem 212).toNat.size ≤ FilterPrice.pointers c n (cvpBits A t).length

theorem filtered (full : LinearIndependent ℚ A.col) (hn : 0 < n)
    (ready : RunArgs.StateAt c A t x us s) (site : Guest.Placed P s.pc (GridSwitch.program s.pc)) :
    ∃ z, Local P s z (GridSwitch.price c s.pc n (cvpBits A t).length) ∧
      z.pc = s.pc+332 ∧ Ready c A t x us z := by
  obtain ⟨a,f,src,lay,loc,sz,free,clean,cap⟩ := before ready
  obtain ⟨z,mv,pc,out⟩ :=
    GridSwitch.execute full hn src lay loc sz free ready.counters cap ready.live site
  have scanned := read out
  have limit := GridSwitch.nextBound (replay A x n).basis c (dest f m n)
  refine ⟨z,mv,pc,⟨s,_,ready,free,out⟩,mv.live,mv.well ready.well,scanned.1,scanned.2,?_,?_⟩
  · rw [out.cursor,Int.toNat_natCast]
    intro j hj
    exact (out.stable _ (.inr (.inr (.inr hj)))).trans (clean _ (limit.1.trans hj))
  · rw [out.cursor,Int.toNat_natCast]
    exact (Nat.size_le_size limit.2).trans
      (FilterPrice.offset cap (FilterWidths.grid_bound full t x).1 (Nat.le_add_right ..))

def program (pc : ℕ) := GridArgs.code pc ++ GridSwitch.program (pc+40)
def price (c : Schedule) (pc : ℕ) : Cost :=
  fun n L => RunArgs.price c pc n L + GridSwitch.price c (pc+40) n L

theorem length (pc : ℕ) : (program pc).length = 372 := by
  rw [program,List.length_append,GridArgs.code_length,GridSwitch.length]

theorem rate {ρ δ : ℝ} (fit : Fits c ρ δ) (pc : ℕ) : HasRate (price c pc) 0 :=
  (RunArgs.rate c pc).add (GridSwitch.rate fit (pc+40))

theorem execute (full : LinearIndependent ℚ A.col) (hn : 0 < n) (hq : 0 < c.q)
    (ready : WalkGate.Input c A t x us s)
    (support : us ∈ (ForestInput.moving (replay A x n).basis RecPlan.fair
      (NetCall.service S U) c 4).support) (pl : Guest.Placed P s.pc (program s.pc)) :
    ∃ z, Local P s z (price c s.pc n (cvpBits A t).length) ∧ z.pc = s.pc+372 ∧
      Ready c A t x us z := by
  unfold program at pl
  obtain ⟨v,step,pc,data⟩ := RunArgs.execute full hq ready support (Compile.placed_left pl)
  have right := Compile.placed_right pl
  rw [GridArgs.code_length,← pc] at right
  obtain ⟨z,scan,last,out⟩ := filtered full hn data right
  rw [pc] at scan last
  exact ⟨z,step.join scan,last,out⟩

#print axioms program
#print axioms rate
#print axioms before
#print axioms filtered
#print axioms execute
end CVPRelease.Positions
