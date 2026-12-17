import ExactCVP.ReleaseOrderPairRun
import ExactCVP.ReleaseOrientSwitch

/-! # Linking the real two-order image into the product test -/
namespace CVPRelease.OrientLink
open LinftySVP.Algorithm (Program State Memory bits addressBits)
open OrientFork (Request Packet Caps Replies Raw)
open OrientSwitch (High DenseEntry Frame)
open Spec (Coeff)
open DenseFeed (Source Side Input)
open CVP.Parameters (Fits)

variable {m n : ℕ}

def slot (Z : Program) : OrientSwitch.Slot := fun pc => OrderPair.program pc Z
def program (pc : ℕ) (Z : Program) := OrientSwitch.program (slot Z) pc

theorem length (pc : ℕ) (Z : Program) : (program pc Z).length = 7047 + 32*Z.length := by
  rw [program,OrientSwitch.length,slot,OrderPair.length];omega

def data (r : Request m n) : Source m n :=
  ⟨r.c,r.B,r.t,r.w,r.xs,r.ys,r.x,r.y,r.shift,r.F,r.matrix,r.target⟩

def width (r : Request m n) := ScoreRAM.wireWidth r.B r.t (r.inputBits+1)

theorem signed (r : Request m n) : OrderSide.SignedData (data r) (width r) := by
  have large : r.inputBits+1 ≤ width r := le_max_right ..
  obtain ⟨a,b⟩ := ScoreRAM.cleared_bits r.B r.t (r.inputBits+1)
  refine ⟨?_,?_,?_,a,b⟩
  · intro i j
    exact (r.fits.left _ (List.get_mem r.xs i) j).trans ((Nat.le_add_right ..).trans large)
  · intro i j
    exact (r.fits.right _ (List.get_mem r.ys i) j).trans ((Nat.le_add_right ..).trans large)
  · intro j
    change bits (ActualTags.bitLift r.w j) ≤ _
    rcases ActualTags.bitLift_binary r.w j with eq | eq <;> rw [eq]
    · exact Nat.zero_le _
    · exact (show 1 ≤ r.inputBits+1 by omega).trans large

variable {r : Request m n} {P Z : Program} {s z v : State} {T : ℕ → ℕ}
    {K w : ℕ} {ρ δ : ℝ} {x : Replies n}

theorem from_test (e : DenseEntry r (slot Z) P s z) : Input (data r) z.mem := by
  have h := e.raw
  have l := h.layout
  have hi := e.high
  have b := h.regs
  exact ⟨e.positive.2.2.2,⟨⟨hi.left,l.left.last⟩,⟨hi.right,l.right.last⟩,
    ⟨hi.shift,l.shift.last⟩,⟨hi.matrix,l.matrix.last⟩,⟨hi.target,l.target.last⟩⟩,
    ⟨h.left,h.right,h.shift,h.matrix,h.target⟩,
    ⟨b.rows,b.cols,b.q,b.h,b.u,b.v,b.x,b.y,b.shift,b.free,b.matrix,b.target,e.quota⟩,e.clean⟩

theorem saved {d : Source m n} {u : Memory} (input : Input d u) :
    OrderFrame.savedBits u ≤ d.width := by
  apply Spill.width_le_iff.mpr
  intro i hi
  let j := OrderFrame.caller[i].val
  change bits (u j) ≤ d.width
  have range : OrderFrame.Caller j :=
    OrderFrame.caller_mem.mp (Spill.mem_registers.mpr ⟨_,List.getElem_mem hi,rfl⟩)
  have a := input.words
  have b := input.layout.bounds
  rcases range with ⟨lo,hi⟩|r
  · interval_cases j
    · rw [a.num];exact b.num
    · rw [a.rank];exact b.rank
    · rw [a.q];exact b.q
    · rw [a.h];exact b.h
    · rw [a.countX];exact b.countX
    · rw [a.countY];exact b.countY
    · rw [a.X];exact b.X
    · rw [a.Y];exact b.Y
    · rw [a.shift];exact b.shift
    · rw [a.frontier];exact b.frontier
    · rw [a.matrix];exact b.matrix
    · rw [a.target];exact b.target
  · rw [r,a.quota];exact b.quota

def bound (r : Request m n) (P Z : Program) (K pc : ℕ) : Caps :=
  let d := data r
  let w := width r
  let ptr := OrderPair.cap d w
  let charge := OrderFrame.fee 49 d.width ptr.size
  let total := OrderFrame.fee 44 d.width (OrderFrame.free d.F).size +
    (OrderPair.firstFee d P Z K w pc +
      (charge + (OrderPair.secondFee d P Z K w pc + charge)))
  ⟨total,w+2,ptr⟩

theorem fee_mono {b c : ℕ} (a k : ℕ) (le : b ≤ c) :
    OrderFrame.fee k b a ≤ OrderFrame.fee k c a := by
  rw [OrderFrame.fee_eq,OrderFrame.fee_eq];gcongr

theorem billed (h : Input (data r) z.mem) (P Z : Program) (K : ℕ) :
    OrderPair.price (data r) P Z K (width r) z ≤ (bound r P Z K z.pc).cost := by
  have keep := fee_mono (OrderPair.cap (data r) (width r)).size 49 (saved h)
  exact Nat.add_le_add (fee_mono _ _ (saved h)) (Nat.add_le_add_left (Nat.add_le_add keep
    (Nat.add_le_add_left keep _)) _)

theorem deliver (e : DenseEntry r (slot Z) P s z)
    (out : OrderPair.Output (data r) P Z (width r) z x v) (K : ℕ) :
    OrientSwitch.RepliesAt r (slot Z) (bound r P Z K z.pc) s x v := by
  obtain ⟨pc,live,a,b,c,d,f,g,i,j,path,hi,receipt⟩ := out
  let p : Packet n := ⟨OrderFrame.reply b.mem x.1,OrderFrame.reply d.mem x.2,r.F,g⟩
  have keep : Frame r.F z.mem v.mem :=
    ⟨fun i low high => receipt.bank _ (.inl ⟨low,high⟩),receipt.prior⟩
  have size : r.F+17 ≤ g := path.storage.finish.space
  have close : v.pc = OrientSwitch.foldPC (slot Z) s.pc :=
    pc.trans ((OrderPair.end_eq ..).trans e.next)
  refine ⟨live,close,e.kept.trans keep,p,?_,hi,by change r.F ≤ g;omega,receipt.addr,receipt.cursor,receipt.clean,?_⟩
  · exact Prod.ext (OrderFrame.value_reply ..) (OrderFrame.value_reply ..)
  · apply receipt.stream
    · exact Nat.le_add_right ..
    · rw [max_self]
      exact le_max_right ..

theorem supplies (fit : Fits r.c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ)) :
    OrientSwitch.Supplies r (slot Z)
      (bound r P Z K (OrientSwitch.densePC s.pc)) Z T P s := by
  intro _ z _ entry
  have input := from_test entry
  obtain ⟨μ,run,_⟩ := OrderPair.execute (d:=data r) fit calls rate input (signed r)
    entry.live entry.placed
  have pay := SearchFork.weaken run (billed input P Z K)
  rw [← entry.site]
  exact ⟨μ,pay.segment,pay.law,fun y hy => ⟨deliver entry (pay.post y hy).1 K,(pay.post y hy).2⟩⟩

theorem execute (fit : Fits r.c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (a : Raw r s.mem) (hi : High r) (clean : Guest.Clean r.F s.mem)
    (live : s.halted = false) (put : Guest.Placed P s.pc (program s.pc Z)) :
    ∃ μ, FlagImage.Stage P s
      (OrientSwitch.charge r r.inputBits (OrientSwitch.exitPC (slot Z) s.pc)
        (bound r P Z K (OrientSwitch.densePC s.pc)))
      (Orient.law r.c r.B r.t r.w r.xs r.ys Z T) (OrientSwitch.Output r (slot Z) s) μ ∧
      μ.map (fun e => OrientFork.read n e.state.mem) = Orient.law r.c r.B r.t r.w r.xs r.ys Z T :=
  OrientSwitch.caller a hi clean live put (supplies fit calls rate)

#print axioms program
#print axioms length
#print axioms signed
#print axioms billed
#print axioms deliver
#print axioms supplies
#print axioms execute
end CVPRelease.OrientLink
