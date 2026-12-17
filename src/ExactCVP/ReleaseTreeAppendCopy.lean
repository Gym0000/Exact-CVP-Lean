import ExactCVP.ReleaseTreeAppendCode

/-! # The live handoff from a realized peel to the collector -/

namespace CVPRelease.TreeAppend

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open CVPRelease.Flow (Segment Exit)
open LeafBatch (Job Row Route)
open FlagImage (Stage)
open CVP.IntegerAveraging (Vec)
open TreeEdge (Args floorAddr)
open AppendRoots (cursor Controller)

variable {d r D c : ℕ} {J : Job d r D c} {a : Args} {P : Program} {s z : State}

open RouteKeysRAM.Table (bitCount bitCount_eq)
open TreeEdge (batch)
variable {xs ys : List (Vec (15*d+r))} {left q : ℕ} {m : Memory} {v : State}
    {y : Exit (TreeEdge.Sample (15*d+r))}

/-- The controller is reconstructed from the post-peel registers. The source
witness is obtained by opening the branch, including its actual routing tape. -/
structure Feeds (J : Job d r D c) (a : Args) (xs : List (Vec (15*d+r))) (left : ℕ)
    (ys : List (Vec (15*d+r))) (m : Memory) : Prop where
  controller : Controller a.acc (left+1) xs m
  fromPeel : ∃ marks : List (Vec (15*d+r)), ∃ t : (batch J a marks).Tape,
    let u := (batch J a marks).source t
    PeelRAM.Output u a.B m ∧ AppendRoots.RoomFor u a.B a.acc xs ∧
    PeelRAM.answer u a.B = ys ∧ u.table.coeffBits ≤ J.W.width

theorem inner_layout (b : J.Layout) : (inner J).Layout :=
  ⟨b.first,b.sums,b.records,b.rows,b.pairs,b.tape,b.matrix,b.tmp⟩

theorem inner_matrix (g : TreeEdge.Layout J a) : TreeEdge.Layout (inner J) a :=
  ⟨g.high,g.below⟩

theorem handoff (b : J.Layout) (res : Reserve J a xs left s.mem) (start : Saved J a P s v)
    (p : TreeEdge.Branch (inner J) a P v y) :
    Feeds J a xs left y.value.output y.state.mem := by
  have layout := inner_layout b
  have fr := (p.account layout).frame
  have app := (p.output layout).append
  have old : WordsAt y.state.mem a.acc (cw xs) := by
    apply res.old
    intro i hi lo
    exact (fr i (TreeEdge.writes_old layout hi lo)).trans
      (start.move.frame _ (by rw [mem_save]; omega))
  refine ⟨⟨res.high,by rw [app.prior,res.count],app.acc,by rw [app.remaining,res.pending],old⟩,?_⟩
  cases p with
  | @done x w out final dur hist _ l _ call t =>
    have first := hist.result layout
    let u := batch J a x.value
    have bound : floorAddr J ≤ u.free := by
      have lo : floorAddr J ≤ J.stop := (TreeEdge.floor_le b).trans (Nat.le_add_right ..)
      change floorAddr J ≤ (batch J a x.value).free
      rw [TreeEdge.peelBase_eq (J := J) first.length]
      unfold TreeEdge.peelBase TreeEdge.pathBase
      omega
    exact ⟨x.value,t,(call.peel t).path.returned.value,
      AppendRoots.RoomFor.of_quota (res.room.trans bound),u.online_eq t,
      TreeEdge.coeff_le (J := inner J) (a := a) first.data⟩

def copyTicks (n h : ℕ) := AppendRoots.ticks (h*n)

def copyWidth (J : Job d r D c) (a : Args) :=
  bitCount (max (TreeEdge.ceiling J a) (J.pc+1630))

def copyUnit (J : Job d r D c) (a : Args) :=
  let A := copyWidth J a
  1 + 3*A + Nat.pow (J.W.width + bitCount a.prior + bitCount a.remaining + A + 3) 2

/-- The window is that of the original collector. Its coefficient width
comes from the generated table, independently of the old coefficients. -/
structure Copy (J : Job d r D c) (a : Args) (xs : List (Vec (15*d+r))) (left : ℕ)
    (ys : List (Vec (15*d+r))) (P : Program) (s z : State) : Prop where
  incoming : Controller a.acc (left+1) xs s.mem
  physical : ∃ marks : List (Vec (15*d+r)), ∃ t : (batch J a marks).Tape,
    let u := (batch J a marks).source t
    PeelRAM.Output u a.B s.mem ∧ AppendRoots.RoomFor u a.B a.acc xs ∧
    PeelRAM.answer u a.B = ys ∧ AppendRoots.Physical P u a.B a.acc left xs s z
  appended : AppendRoots.Appended (s.mem 110).toNat a.acc left xs ys s.mem z.mem
  pc : z.pc = s.pc+20
  live : z.halted = false
  returned : run P (copyTicks (15*d+r) ys.length) s = PMF.pure z
  route : Route P s.pc z.pc (AppendRoots.writes (cursor a.acc xs) (ys.length*(15*d+r)))
    s z (copyTicks (15*d+r) ys.length)
  time : z.time ≤ s.time + copyUnit J a * copyTicks (15*d+r) ys.length

theorem collect (feed : Feeds J a xs left ys s.mem)
    (ptr : (s.mem 115).toNat ≤ TreeEdge.ceiling J a) (h : TreeEdge.AppendRegs a s.mem)
    (pc : s.pc = J.pc+1610) (live : s.halted = false)
    (code : At P s.pc (AppendRoots.code s.pc)) : ∃ z, Copy J a xs left ys P s z := by
  obtain ⟨ctr,marks,t,o,room,eq,small⟩ := feed
  subst ys
  let u := (batch J a marks).source t
  obtain ⟨z,e⟩ := AppendRoots.placed o ctr room live code
  have exactRun := e.trace.toExactRun
  obtain ⟨w,_,ret⟩ := PickRow.returning live exactRun.steps exactRun.frame exactRun.writes
  have same := (ret.placed P code _ le_rfl).run
  rw [e.returned.span.run] at same
  have eq : z = w := (PMF.mem_support_pure_iff ..).mp
    (same ▸ (show z ∈ (PMF.pure z).support from (PMF.mem_support_pure_iff ..).mpr rfl))
  subst w
  refine ⟨z,ctr,⟨marks,t,o,room,rfl,e⟩,?_,e.returned.pc,e.returned.live,e.returned.span.run,
    Route.returning ret code,?_⟩
  · rw [o.base,Int.toNat_natCast]
    exact e.returned.value.toAppended
  · have pay := e.live_price o ctr
    simp only [o.count,h.prior,h.remaining,Int.toNat_natCast] at pay
    have le : (max (s.mem 115).toNat (s.pc+20)).size ≤ copyWidth J a := by
      rw [copyWidth,bitCount_eq,pc]
      exact Nat.size_le_size (max_le_max ptr le_rfl)
    refine pay.trans (Nat.add_le_add_left (Nat.mul_le_mul ?_ ?_) _)
    · simp only [copyUnit,bitCount_eq]
      apply Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 le) _)
      exact Nat.pow_le_pow_left (Nat.add_le_add_right
        (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right small _) _) le) _) _
    · rw [copyTicks,AppendRoots.ticks_eq]
      exact le_rfl

/-- Complete library contract for the very same placed collector. -/
theorem Copy.calls (e : Copy J a xs left ys P s z) :
    let dst := cursor a.acc xs
    let n := 15*d+r
    let k := copyTicks n ys.length
    let E := AppendRoots.writes dst (ys.length*n)
    (∃ W, Runs W AppendRoots.program s.mem k E
      (fun v => v = z.mem ∧ Controller a.acc left (xs++ys) v)) ∧
    PrefixIn AppendRoots.program s.mem k E ∧ WritePrefix P s k E ∧
    SameOutside E s.mem z.mem ∧
    Chunks.Follows P s (AppendRoots.schedule (s.mem 110).toNat dst (ys.length*n) s.mem) ∧
    z.mem 117 = s.mem 117 + s.mem 212 ∧ z.mem 119 = s.mem 119 - 1 := by
  obtain ⟨marks,t,o,_,eq,physical⟩ := e.physical
  subst ys
  obtain ⟨add,sub⟩ := e.appended.debit e.incoming o.count
  refine ⟨⟨_,physical.trace.toExactRun.runs ⟨rfl,e.appended.controller⟩⟩,
    physical.returned.prefixIn,physical.returned.writes,e.appended.frame,?_,add,sub⟩
  rw [o.base,Int.toNat_natCast]
  exact physical.observed

theorem Copy.bank (e : Copy J a xs left ys P s z)
    (lo : 120 ≤ q) (hi : q < 200) : z.mem q = s.mem q :=
  AppendRoots.bank (e.incoming.high.trans_le (Nat.le_add_right ..)) e.appended.frame
    (by omega) (by omega) (by omega) (by omega)

#print axioms handoff
#print axioms copyUnit
#print axioms collect
#print axioms Copy.calls
end CVPRelease.TreeAppend
