import ExactCVP.ReleaseEndLeafFreshInput
import ExactCVP.ReleaseEndLeafPrefix

/-! # Paying for the actual tape draw with a local address bound -/

namespace CVPRelease.EndLeaf

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open PickRow (Prepared Bases)

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {d r D k H Y p dst : ℕ} {q : Request d r D k} {a : Bases}
    {s : State} {P : Program}

/-- Both reservations, in bits, including all unvisited blocks. -/
def tapeLimit (n s L H : ℕ) :=
  (s+2)*(2*L+s+3) + n * (774840978 * Nat.pow (s+3) 2 * (H+4*s+42))

def drawCap (q : Request d r D k) (a : Bases) (p dst pc H : ℕ) : Adaptive.Charge :=
  let n := 15*d+r
  let L := ScalarBounds.bits q.xs.length
  let B := tapeLimit n q.base.leaf.p L H
  let A := addressWidth (baseBits a p dst (pc+15)) n q.base.leaf.p L H
  ⟨8*B+8, ReverseRAM.charge A B (8*B+8)⟩

def freshCap (q : Request d r D k) (a : Bases) (p dst pc H Y : ℕ) : Adaptive.Charge :=
  let first := drawCap q a p dst pc H
  let last := cap q.base a p dst (pc+15) H Y
  ⟨first.ticks + last.ticks, first.time + last.time⟩

theorem Request.length (q : Request d r D k) : q.base.leaf.length = q.reader.count :=
  q.base.length_eq

theorem tape_le (hq : 0 < q.Q) (fields : PickRow.Chart q.base.leaf H) :
    q.reader.count ≤ tapeLimit (15*d+r) q.base.leaf.p (ScalarBounds.bits q.xs.length) H := by
  have hw := reservation fields
  refine (SeriesRows.count q.A q.hk q.t q.Q q.nOrig q.i q.J q.xs hq).trans ?_
  exact Nat.add_le_add_left (Nat.mul_le_mul q.hk
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right hw _) _))) _

theorem src_le (q : Request d r D k) (a : Bases) (p dst H Y : ℕ) :
    a.src + q.reader.count ≤ (window q.base a p dst H Y).hi := by
  rw [← q.length]
  apply le_trans _ (reader_window q.base a p dst H Y).1
  simp only [PickRow.Leaf.joinedWindow,PickRow.Leaf.window,PickRow.window,PickRow.high]
  exact le_max_of_le_right (le_max_left ..)

theorem draw_bound (hq : 0 < q.Q) (fields : PickRow.Chart q.base.leaf H)
    (a : Bases) (p dst pc : ℕ) (high : 257 < a.src) :
    let w := Draw.tightWindow a.src q.reader.count high
    let cost := drawCap q a p dst pc H
    TapeRAM.tapeTicks q.reader.count ≤ cost.ticks ∧
    w.unit (pc+15) * TapeRAM.tapeTicks q.reader.count ≤ cost.time := by
  intro w cost
  have size := tape_le hq fields
  have addr := (Nat.size_le_size (max_le_max_right (pc+15) (src_le q a p dst H 0))).trans
    (address_le hq fields a p dst (pc+15) 0 (len := 0) (by decide))
  have fuel : TapeRAM.tapeTicks q.reader.count ≤ cost.ticks := by
    rw [TapeRAM.tape_ticks]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ size) _
  refine ⟨fuel,Nat.mul_le_mul ?_ fuel⟩
  rw [MatVec.price_eq]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 addr) _)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add size addr) 3) 2)

/-- All clocks and instruction bounds for the writer use the same
placement as the leaf. Even a long unused host suffix costs nothing. -/
theorem draw_local (b : FreshLayout q a p dst) (hq : 0 < q.Q)
    (fields : PickRow.Chart q.base.leaf H) (h : FreshInput q a p dst s.mem)
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered freshText) s.pc)) :
    let L := q.reader.count
    let w := Draw.tightWindow a.src L b.reader.srcHigh
    let first := drawCap q a p dst s.pc H
    TapeRAM.TapeRun w P s a.src L ∧
      PrefixIn TapeRAM.tapeText s.mem (TapeRAM.tapeTicks L) (TapeRAM.tapeWrites a.src L) ∧
      PrefixBounds P s (TapeRAM.tapeTicks L) w.hi (w.env (s.pc+15)).width ∧
      TapeRAM.PrefixSafe P s (TapeRAM.tapeTicks L) first.time (TapeRAM.tapeWrites a.src L) ∧
      (∀ j < TapeRAM.tapeTicks L, ∀ u ∈ (run P j s).support,
        s.pc ≤ u.pc ∧ u.pc < s.pc+15) := by
  intro L w first
  let C := TapeRAM.image TapeRAM.tapeText s.pc
  let Q := shortHost s.pc C
  have actual : At P s.pc C := code.first
  have len : C.length = 15 := by
    rw [show C = fragment ctl (lowered TapeRAM.tapeText) s.pc from rfl,
      LinftySVP.Algorithm.Structured.fragment_length,TapeRAM.tape_size]
  have last : Q.length = s.pc+15 := by simp [Q,shortHost,len]
  have localRun := TapeRAM.tape_run (w := w) b.reader.srcHigh le_rfl h.draw live (short_at s.pc C)
  have ctrl := local_control (count := TapeRAM.tapeTicks L) actual
    (fun _ hi _ hu => (localRun.call.prefix_safe hi hu).1)
  have bounds := localRun.call.bounds
  have safe := localRun.call.prefix_resources
  rw [last] at bounds safe
  have cost := (draw_bound hq fields a p dst s.pc b.reader.srcHigh).2
  refine ⟨TapeRAM.tape_run b.reader.srcHigh le_rfl h.draw live actual,
    TapeRAM.tape_prefixIn (w := w) b.reader.srcHigh le_rfl h.draw,?_,?_,?_⟩
  · intro j hj u hu hu' i hi
    have same := (ctrl.2 j hj u hu).2.2
    rw [same] at hi
    rw [ctrl.1 j hj.le] at hu
    exact bounds j hj u hu hu' i hi
  · intro j hj u hu
    rw [ctrl.1 j hj] at hu
    obtain ⟨on,fr,time,peak,sp⟩ := safe j hj u hu
    have inc := Nat.mul_le_mul_left 2 cost
    exact ⟨on,fr,time.trans (Nat.add_le_add_left cost _),peak.trans (Nat.add_le_add_left inc _),
      sp.trans (Nat.add_le_add_left inc _)⟩
  · intro j hj u hu
    obtain ⟨lo,top,_⟩ := ctrl.2 j hj u hu
    rw [len] at top
    exact ⟨lo,top⟩

#print axioms tapeLimit
#print axioms drawCap
#print axioms freshCap
#print axioms Request.length
#print axioms tape_le
#print axioms draw_bound
#print axioms draw_local

end CVPRelease.EndLeaf
