import ExactCVP.ReleaseTreeEdgeTrace

/-! # Dense output, append descriptors and caller memory -/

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

/-- The two output buffers are contiguous. Capacity and the actual
row count are separate even when the row stride vanishes. -/
def ceiling (J : Job d r D c) (a : Args) :=
  peelBase J a + (a.j+1)*(15*d+r) + 2*J.k*((15*d+r)+10) + a.B*((15*d+r)+4)

structure Output (J : Job d r D c) (a : Args) (xs : List (Row (15*d+r))) (m : Memory) : Prop where
  value : PeelRAM.readback (15*d+r) m = xs
  count : m 212 = xs.length
  debit : m 204 = ((a.B-xs.length : ℕ) : ℤ)
  length : xs.length ≤ a.B
  base : m 110 = ((m 110).toNat : ℤ)
  start : peelBase J a ≤ (m 110).toNat
  routes : m 111 = (((m 110).toNat + a.B*(15*d+r) : ℕ) : ℤ)
  free : m 115 = (((m 111).toNat + a.B : ℕ) : ℤ)
  last : (m 115).toNat ≤ ceiling J a
  dense : Edge.TableAt m (m 110).toNat xs.get
  small : Edge.FitsTable J.W.width xs.get
  consumed : ∀ i < xs.length, m ((m 111).toNat+i) = 0
  append : AppendRegs a m
  dim : m 100 = d
  cols : m 101 = r
  matrix : m 105 = a.mat
  groups : m 114 = (Front.groups a.j : ℤ)

theorem Branch.output (p : Branch J a P s y) (b : J.Layout) :
    Output J a y.value.output y.state.mem := by
  cases p with
  | @done x v out final dur hist _ l _ call t =>
    let u := batch J a x.value
    let src := u.source t
    have res := hist.result b
    have last := call.peel t
    have o := last.path.returned.value
    have endX : PeelRAM.routes src a.B = PeelRAM.dest src a.B + a.B*src.n := by
      rw [← PeelRAM.bottom_dim src]; rfl
    have endR : PeelRAM.firstFree src a.B = PeelRAM.routes src a.B + a.B := rfl
    have keep (i : ℕ) (fixed : PeelRAM.fixed i) : (final t).mem i = (out t).mem i :=
      last.path.exactPath.frame _ (PeelRAM.writes_fixed (call.handoff t).valid
        (call.handoff t).high fixed)
    have lim : PeelRAM.ceiling src a.B = ceiling J a := by
      change u.free + (a.j+1)*(15*d+r) + 2*x.value.length*((15*d+r)+10) +
        a.B*((15*d+r)+4) = _
      rw [peelBase_eq res.length,res.length]; rfl
    change Output J a (u.result t) (final t).mem
    refine ⟨last.value,last.count,last.left,u.result_le t,?_,?_,?_,?_,
      o.range.2.2.2.trans_eq lim,?_,?_,?_,append_kept l.valid l.append call t,
      (keep 100 (.inl rfl)).trans (call.handoff t).input.dim,
      (keep 101 (.inr (.inl rfl))).trans (call.handoff t).input.cols,
      (keep 105 (.inr (.inr (.inl rfl)))).trans (call.handoff t).input.mat,
      (keep 114 (.inr (.inr (.inr (.inl rfl))))).trans (call.handoff t).groups⟩
    · rw [last.dest,Int.toNat_natCast]
    · exact (peelBase_eq (a := a) res.length).symm.trans_le o.range.1
    · rw [last.dest,Int.toNat_natCast]
      exact o.pathBase.trans (congrArg Nat.cast endX)
    · rw [o.pathBase,Int.toNat_natCast]
      exact last.free.trans (congrArg Nat.cast endR)
    · rw [last.dest,Int.toNat_natCast]
      exact (PeelRAM.words_iff ..).mp last.words
    · rw [← u.online_eq t]
      exact fun i k => (PeelRAM.answer_fits src a.B _ (List.get_mem ..) k).trans
        (coeff_le (a := a) res.data)
    · rw [o.pathBase,Int.toNat_natCast]
      exact last.consumed

theorem Output.beyond {xs : List (Row (15*d+r))} {m : Memory} (o : Output J a xs m) :
    J.stop ≤ (m 115).toNat := by
  have start := o.start
  unfold peelBase pathBase at start
  rw [o.free,o.routes,Int.toNat_natCast,Int.toNat_natCast]
  omega

/-- The consumer gets the new dense list and the caller's original
append parameters. All high data outside the writable intervals survive. -/
structure Ret (J : Job d r D c) (a : Args) (s : State) (xs : List (Row (15*d+r)))
    (z : State) : Prop extends Output J a xs z.mem where
  pc : z.pc = s.pc + 1608
  live : z.halted = false
  frame : SameOutside (writes J (z.mem 115).toNat) s.mem z.mem
  old : ∀ i, 256 < i → i < floorAddr J → z.mem i = s.mem i
  raw : Raw J a z.mem
  tail : ∀ i, (z.mem 115).toNat ≤ i → z.mem i = s.mem i

theorem Branch.ret (p : Branch J a P s y) (b : J.Layout) (g : Layout J a)
    (raw : Raw J a s.mem) (pc : s.pc = J.pc) : Ret J a s y.value.output y.state := by
  have o := p.output b
  have fr := (p.account b).frame
  have keep (i : ℕ) (hi : 256 < i) (lo : i < floorAddr J) :=
    fr i (writes_old b hi lo)
  refine ⟨o,?_,?_,fr,keep,raw.keep g keep,fun i h => fr i (writes_after b o.beyond h)⟩
  · cases p with
    | done _ _ l _ call t =>
      exact (call.exit_pc t).trans (by rw [l.pc,pc])
  · cases p with
    | done _ _ _ _ call t => exact (call.peel t).path.returned.live

#print axioms ceiling
#print axioms Branch.output
#print axioms Output.beyond
#print axioms Branch.ret

end CVPRelease.TreeEdge
