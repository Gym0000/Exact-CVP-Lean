import ExactCVP.ReleaseTreeAppendCost

/-! # Stopped traces with branch-specific frontiers and append extents -/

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

variable {xs ys : List (Vec (15*d+r))} {left q h endPtr : ℕ} {m v : Memory}
    {x : Exit (List (Vec (15*d+r)))}

def writes (J : Job d r D c) (a : Args) (xs : List (Vec (15*d+r))) (h endPtr : ℕ) :=
  Transfers.touched save ∪ (edgeWrites J endPtr ∪
    (AppendRoots.writes (cursor a.acc xs) (h*(15*d+r)) ∪ Transfers.touched publish))

theorem writes_bank (hi : 256 < a.acc) (lo : 120 ≤ q) (top : q < 200) (ne : q ≠ 168) :
    q ∉ writes J a xs h endPtr := by
  have off : q ∉ edgeWrites J endPtr :=
    fun hit => (Finset.mem_sdiff.mp hit).2 (mem_rg.mpr ⟨lo,top⟩)
  simp only [writes,Finset.mem_union,mem_save,off,false_or,AppendRoots.mem_writes,mem_publish,cursor]
  omega

theorem writes_high (hi : 256 < q) (hit : q ∈ writes J a xs h endPtr) :
    q ∈ TreeEdge.writes J endPtr ∨
    (cursor a.acc xs ≤ q ∧ q < cursor a.acc xs + h*(15*d+r)) := by
  simp only [writes,Finset.mem_union,mem_save,edgeWrites,Finset.mem_sdiff,
    AppendRoots.mem_writes,mem_publish] at hit
  by_cases e : q ∈ TreeEdge.writes J endPtr
  · exact .inl e
  simp only [e,false_and,false_or] at hit
  exact .inr (by omega)

/-- A read-only region can be interleaved with the working areas.
Only the actual extension of the concatenation is excluded below the floor. -/
structure Kept (J : Job d r D c) (a : Args) (xs : List (Vec (15*d+r)))
    (h endPtr : ℕ) (m v : Memory) : Prop where
  frame : SameOutside (writes J a xs h endPtr) m v
  bank : ∀ i, 120 ≤ i → i < 200 → i ≠ 168 → v i = m i
  earlier : ∀ i, 256 < i → i < cursor a.acc xs → v i = m i
  other : ∀ i, 256 < i → cursor a.acc xs+h*(15*d+r) ≤ i → i < floorAddr J → v i = m i
  old : WordsAt v a.acc (cw xs)
  tail : ∀ i, endPtr ≤ i → v i = m i

theorem keep (b : J.Layout) (res : Reserve J a xs left m)
    (cap : h ≤ a.B) (last : J.stop ≤ endPtr) (fr : SameOutside (writes J a xs h endPtr) m v) :
    Kept J a xs h endPtr m v := by
  have off (i : ℕ) (hi : 256 < i) (lo : i < floorAddr J)
      (apart : i < cursor a.acc xs ∨ cursor a.acc xs+h*(15*d+r) ≤ i) : v i = m i := by
    apply fr
    intro hit
    exact (writes_high hi hit).elim (TreeEdge.writes_old b hi lo) (by omega)
  have before (i : ℕ) (hi : 256 < i) (lo : i < cursor a.acc xs) :=
    off i hi (lo.trans_le res.end_le) (.inl lo)
  refine ⟨fr,fun i lo top ne => fr _ (writes_bank res.high lo top ne),before,
    fun i hi lo top => off i hi top (.inr lo),?_,?_⟩
  · intro i
    exact (before _ (res.high.trans_le (Nat.le_add_right ..))
      (Nat.add_lt_add_left (i.isLt.trans_eq (AppendRoots.cw_size _)) _)).trans (res.words i)
  · intro i atEnd
    have high : 256 < i := b.high.trans_le
      ((show J.dst ≤ J.stop from Nat.le_add_right ..).trans (last.trans atEnd))
    have top := (res.room.trans (TreeEdge.floor_le b)).trans
      ((show J.dst ≤ J.stop from Nat.le_add_right ..).trans (last.trans atEnd))
    apply fr
    intro hit
    have cut := Nat.mul_le_mul_right (15*d+r) cap
    exact (writes_high high hit).elim (TreeEdge.writes_after b last atEnd) (by omega)

theorem Path.route (path : Path J a xs left P s x) (b : J.Layout) (g : TreeEdge.Layout J a)
    (pc : s.pc = J.pc) :
    Route P s.pc (s.pc+1637) (writes J a xs x.value.length (x.state.mem 115).toNat)
      s x.state x.ticks := by
  cases path with
  | @done v z y start p last =>
    have mid : v.pc = (inner J).pc := start.move.next.trans (by rw [pc]; rfl)
    have ret := p.ret (inner_layout b) (inner_matrix g) start.input.raw mid
    have a1 : v.pc = s.pc+2 := start.move.next
    have a2 : y.state.pc = v.pc+1608 := ret.pc
    have a3 : (inner J).pc = s.pc+2 := by rw [pc]; rfl
    have free := last.free
    obtain ⟨w,copy,post⟩ := last.steps
    have a4 := copy.pc
    have a5 : z.pc = w.pc+7 := post.move.next
    have edge := edge_route (inner_layout b) p
    rw [← free] at edge
    exact ((move_route start.move).mono le_rfl (by omega : v.pc ≤ s.pc+1637)
      Finset.subset_union_left).seq
      ((edge.mono (by omega) (by omega)
        (Finset.subset_union_left.trans Finset.subset_union_right)).seq
        ((copy.route.mono (by omega) (by omega) (Finset.subset_union_left.trans
          (Finset.subset_union_right.trans Finset.subset_union_right))).seq
          ((move_route post.move).mono (by omega) (by omega) (Finset.subset_union_right.trans
            (Finset.subset_union_right.trans Finset.subset_union_right)))))

theorem Path.bounds (path : Path J a xs left P s x) (b : J.Layout) :
    x.value.length ≤ a.B ∧ J.stop ≤ (x.state.mem 115).toNat ∧
    (x.state.mem 115).toNat ≤ TreeEdge.ceiling J a := by
  cases path with
  | @done v z y start p last =>
    have o := p.output (inner_layout b)
    change y.value.output.length ≤ a.B ∧ J.stop ≤ (z.mem 115).toNat ∧
      (z.mem 115).toNat ≤ TreeEdge.ceiling J a
    rw [last.free]
    exact ⟨o.length,o.beyond,o.last⟩

/-- Each prefix is charged along its own path through the host, ending at
that path's live return. The high frame is tight to the actual copied length. -/
def Accounting (J : Job d r D c) (a : Args) (xs : List (Vec (15*d+r)))
    (P : Program) (s : State) (x : Exit (List (Vec (15*d+r)))) : Prop :=
  let h := x.value.length
  let f := (x.state.mem 115).toNat
  ∃ q op, LeafBatch.Trace P s.pc (s.pc+1637) (writes J a xs h f) s x.state x.ticks q op ∧
    x.state.time = s.time + ∑ i ∈ Finset.range x.ticks, instructionCost (q i).mem (op i) ∧
    x.state.peak = max s.peak ((Finset.range x.ticks).sup fun i => space (q (i+1)).mem) ∧
    ∀ j ≤ x.ticks, q j ∈ (run P j s).support ∧
      Kept J a xs h f s.mem (q j).mem ∧
      (q j).time ≤ s.time+price J a h ∧
      (q j).peak ≤ TapeRAM.baseline s+2*price J a h ∧
      space (q j).mem ≤ TapeRAM.baseline s+2*price J a h

theorem Path.account (path : Path J a xs left P s x) (b : J.Layout) (g : TreeEdge.Layout J a)
    (res : Reserve J a xs left s.mem) (pc : s.pc = J.pc) : Accounting J a xs P s x := by
  obtain ⟨q,op,tr⟩ := (path.route b g pc).trace
  have time := path.time b
  obtain ⟨fees,_,peak⟩ := tr.fees time
  obtain ⟨cap,lo,_⟩ := path.bounds b
  refine ⟨q,op,tr,fees,peak,fun j hj => ?_⟩
  obtain ⟨mem,fr,tm,pk,sp⟩ := tr.during time hj
  exact ⟨mem,keep b res cap lo fr,tm,pk,sp⟩

#print axioms writes
#print axioms keep
#print axioms Path.route
#print axioms Path.account
end CVPRelease.TreeAppend
