import ExactCVP.ReleaseTreeEdgeUniversal

/-! # Universal prefixes up to the first possible return -/

namespace CVPRelease.TreeEdge

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Flow (Segment Exit)
open LeafBatch (Job Row Route)
open FlagImage (Stage)
open CVP.IntegerAveraging (Vec)

variable {d r D c : ℕ} {J : Job d r D c} {P : Program} {s z : State}

variable {a : Args} {y : Exit (Sample (15*d+r))} {ν : PMF (Exit (Sample (15*d+r)))}
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
variable {m : Memory} {n : ℕ}

/-- A lower bound for the time spent in each pass, independent of the
realized picker, search path and reverse call. -/
def passFloor (J : Job d r D c) :=
  1+(TapeRAM.tapeTicks J.q.reader.count + (7+MatVec.ticks (15*d+r) (15*d+r)) + 13)

def markFloor (J : Job d r D c) := 10+(J.k*passFloor J+3)

def drawTicks (j k : ℕ) :=
  let l := Front.groupBits j
  (42+6*l) + k*(15+(j+1)*(17*l+21))

def common (J : Job d r D c) (a : Args) :=
  markFloor J + (11+(drawTicks a.j J.k+2))

private theorem path_min {is : List Unit} {x : Exit (List (Row (15*d+r)))}
    (path : Traverse.Path (LeafBatch.visits J P) is s x) :
    is.length*passFloor J ≤ x.ticks := by
  induction path with
  | nil => simp
  | cons first _ ih =>
    obtain ⟨i,j,one⟩ : ∃ i j, LeafBatch.Round J P i j _ _ := first.post
    obtain ⟨_,_,_,_,_,_,_,time,_⟩ := one.realization
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply Nat.add_le_add _ ih
    rw [time,passFloor,EndLeaf.fuel]
    omega

theorem mark_min {x : Exit (List (Row (15*d+r)))} (hist : LeafBatch.History J P s x) :
    markFloor J ≤ x.ticks := by
  obtain ⟨_,_,_,_,path,_,_,clock⟩ := hist.execution
  have low := path_min path
  rw [List.length_replicate] at low
  rw [clock,markFloor]
  omega

theorem Branch.minimum (b : J.Layout) (p : Branch J a P s y) : common J a ≤ y.ticks := by
  cases p with
  | @done x v out final dur hist _ l _ call t =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,clock⟩ := (call.peel t).path.parts
    have peel : 2 ≤ dur t := by rw [clock,PeelRAM.finishTicks]; omega
    refine Nat.add_le_add (mark_min hist) (Nat.add_le_add_left (Nat.add_le_add ?_ peel) _)
    rw [RouteBatch.ticks_eq,show (batch J a x.value).u = J.k from (hist.result b).length]
    exact le_rfl

theorem relocate (b : J.Valid) (pc : ℕ) : ({ J with pc := pc } : Job d r D c).Valid :=
  ⟨⟨b.layout.first,b.layout.sums,b.layout.records,b.layout.rows,b.layout.pairs,
    b.layout.tape,b.layout.matrix,b.layout.tmp⟩,b.positive,b.original,b.small,b.fields⟩

theorem mark_prefixIn (b : J.Valid) (input : J.Input m) :
    PrefixIn LeafBatch.text m (markFloor J) (markWrites J 0 J.k) := by
  rintro P s rfl on site
  let K := {J with pc := s.pc}
  have ok : K.Valid := relocate b s.pc
  apply producer_prefix (s := s) ok ⟨input.count,input.leaf⟩ rfl on site (Finset.Subset.refl _)
  intro x hist i hi
  have le : markFloor J ≤ x.ticks := mark_min (J := K) hist
  omega

private theorem within {xs : List (Row (15*d+r))} (len : xs.length = J.k)
    (t : (batch J a xs).Tape) :
    onlineWrites (batch J a xs) t ⊆ writes J (ceiling J a) := by
  let u := batch J a xs
  have eq : PeelRAM.ceiling (u.source t) a.B = ceiling J a := by
    change u.free + (a.j+1)*(15*d+r) + 2*xs.length*((15*d+r)+10) + a.B*((15*d+r)+4) = _
    rw [peelBase_eq len,len]; rfl
  intro q hit
  apply Finset.mem_union_right
  by_cases hi : 256 < q
  · obtain ⟨lo,top⟩ := online_high t hi hit
    have lower : J.stop ≤ q := lo
    have upper : q < ceiling J a := top.trans_le ((PeelRAM.free_le ..).trans_eq eq)
    exact Finset.mem_union_right _ (mem_rg.mpr ⟨lower,by omega⟩)
  exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))

/-- Every supported prefix is checked if its requested length is common
to all returns. The caller's own instructions after a short return may
of course have a different write set. -/
theorem until_return (b : J.Valid) (g : Layout J a) (input : Input J a s.mem)
    (pc : s.pc = J.pc) (on : s.halted = false) (code : At P s.pc (image s.pc))
    (safe : ∀ w, Branch J a P s w → n ≤ w.ticks) :
    WritePrefix P s n (writes J (ceiling J a)) := by
  apply producer_prefix b input.leaf pc on (sites code).1 Finset.subset_union_left
  intro x hist
  rw [pc] at code
  obtain ⟨_,here,there,_⟩ := sites code
  obtain ⟨v,l⟩ := link_history b.layout g input hist here
  have small : regs ⊆ writes J (ceiling J a) := by
    intro q hit
    rw [mem_regs] at hit
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)))
  apply prefix_det l.paid.returned (writePrefix_mono l.paid.stores small)
  rw [← l.pc] at there
  obtain ⟨out,final,dur,call⟩ := RouteBatch.online_placed l.valid l.input l.paid.live there
  have sub := within (a := a) (hist.result b.layout).length
  have writers : RouteBatch.writes (batch J a x.value) ⊆ writes J (ceiling J a) := by
    obtain ⟨t,_⟩ := (TapeRAM.tapeLaw (batch J a x.value).len).support_nonempty
    exact Finset.subset_union_left.trans (sub t)
  apply prefix_cut (writePrefix_mono call.call.writes writers)
  intro w hw
  rw [call.call.law] at hw
  obtain ⟨t,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
  obtain ⟨_,_,trace⟩ := (producer_route b.layout hist).trace
  have mem := (trace.between (Nat.zero_le _) le_rfl).1
  rw [trace.start,trace.finish,Nat.sub_zero] at mem
  have limit : n ≤ x.ticks+(11+(RouteBatch.ticks (batch J a x.value)+dur t)) :=
    safe _ (.done hist mem l there call t)
  intro j hj
  exact writePrefix_mono (call.peel t).path.returned.writes
    (Finset.subset_union_right.trans (sub t)) _ (by omega)

/-- This bound is uniform over placements, incoming clocks, all random
choices and all contents of the work area consistent with the input. -/
theorem prefixIn (b : J.Valid) (g : Layout J a) (input : Input J a m) :
    PrefixIn program m (common J a) (writes J (ceiling J a)) := by
  rintro P s rfl on site
  let K := {J with pc := s.pc}
  have ok : K.Valid := relocate b s.pc
  have lay : Layout K a := ⟨g.high,g.below⟩
  have start : Input K a s.mem := ⟨⟨input.leaf.count,input.leaf.leaf⟩,⟨input.bank.dim,input.bank.cols,input.bank.level,
    input.bank.matrix,input.bank.quota,input.bank.prior,input.bank.acc,input.bank.remaining⟩,input.raw⟩
  exact until_return (J := K) (s := s) (n := common K a) ok lay start rfl on site
    (fun _ p => p.minimum ok.layout)

#print axioms common
#print axioms mark_min
#print axioms Branch.minimum
#print axioms mark_prefixIn
#print axioms until_return
#print axioms prefixIn

end CVPRelease.TreeEdge
