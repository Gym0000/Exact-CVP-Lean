import ExactCVP.ReleaseRiseFrameStage

/-! # Handoff from the actual descriptor reader to the next ascent -/

namespace CVPRelease.RiseFrame

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured (SameOutside At fragment fragment_seq fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg)
open Spec (Coeff)
open FlagImage (Local Stage)

variable {F G R k w i j : ℕ} {m u v a b : Memory} {W : Window}
  {H : Program} {s t x y z : State} {xs : List (Coeff k)}
variable {slot : Slot} {n r budget : ℕ}
open CVPRelease.Flow (Exit Segment)

variable {p : PMF (List (Coeff k))} {μ : PMF (Exit (List (Coeff k)))}
open Spine (Frame)
open PickScan (Fraction)
open SpineRAM (top)
variable {N d l old : ℕ} {q : Fraction} {fs : List (Frame N)} {hj : j < fs.length}
  {ch : List (Coeff l)}

/-- The original problem, independent of the current projected rank. -/
structure Metadata where
  m : ℕ
  n : ℕ
  packed : ℕ
  D : ℤ
  d : ℕ
  a : ℕ

structure Installed (M : Metadata) (u : Memory) : Prop where
  ambient : u 160 = (M.m : ℤ)
  cols : u 161 = (M.n : ℤ)
  columns : u 162 = (M.packed : ℤ)
  denom : u 163 = M.D
  split : u 165 = (M.d : ℤ)
  cap : u 166 = (M.a : ℤ)

variable {M : Metadata}

theorem Call.metadata (h : Call F m a) (data : Installed M m) : Installed M a :=
  ⟨(h.ports 160 (by decide)).trans data.ambient,(h.ports 161 (by decide)).trans data.cols,
    (h.ports 162 (by decide)).trans data.columns,(h.ports 163 (by decide)).trans data.denom,
    (h.ports 165 (by decide)).trans data.split,(h.ports 166 (by decide)).trans data.cap⟩

theorem Restored.metadata (h : Restored m v) (data : Installed M m) : Installed M v :=
  ⟨h.height.trans data.ambient,h.rank.trans data.cols,h.packed.trans data.columns,
    h.denom.trans data.denom,h.split.trans data.split,h.cap.trans data.cap⟩

/-- The caller needs only the already committed part of high memory. -/
structure Resident (d F count : ℕ) : Prop where
  high : 257 ≤ d
  room : top d count ≤ F

theorem Call.current (h : Call F m a) (lay : Resident d F fs.length)
    (desc : SpineRise.Result d q fs j hj m) : SpineRise.Result d q fs j hj a := by
  have rd := desc.ready.restore (v := a)
    (fun r hr => h.ports r (by omega)) (fun r lo hi =>
      h.prior _ (lay.high.trans lo) (hi.trans_le lay.room))
  have reg (r : ℕ) (lo : 170 ≤ r) (hi : r ≤ 179) : a r = m r := h.ports r (by omega)
  have old := desc.loaded
  refine ⟨⟨rd.toCursor,(reg 170 (by decide) (by decide)).trans old.start,
    (reg 171 (by decide) (by decide)).trans old.num,(reg 172 (by decide) (by decide)).trans old.den,
    (reg 173 (by decide) (by decide)).trans old.index,(reg 174 (by decide) (by decide)).trans old.cut,
    (reg 175 (by decide) (by decide)).trans old.flag,(reg 176 (by decide) (by decide)).trans old.cols⟩,
    ⟨?_,?_⟩,rd.rows⟩
  · intro zero
    unfold SpineRise.Original
    rw [reg 177 (by decide) (by decide),reg 178 (by decide) (by decide),reg 179 (by decide) (by decide)]
    exact desc.choice.original zero
  · intro i eq hi
    unfold SpineRise.Scaled
    rw [reg 177 (by decide) (by decide),reg 178 (by decide) (by decide),reg 179 (by decide) (by decide)]
    exact desc.choice.emit i eq hi

theorem Output.ready (out : Output F G R m xs v) (lay : Resident d F fs.length)
    (rd : SpineRise.Ready d q fs j m) : SpineRise.Ready d q fs j v := by
  apply rd.restore
  · rintro _ (rfl | rfl | rfl)
    · exact out.original
    · exact out.cursor
    · exact out.left
  · exact fun _ lo hi => out.saved.prior _ (lay.high.trans lo) (hi.trans_le lay.room)

/-- A positive remaining count selects a genuine projected emission. The
ordinal is the already decremented count, even for equal adjacent offsets. -/
structure Ascending (M : Metadata) (d F old : ℕ) (q : Fraction) (fs : List (Frame N))
    (i : ℕ) (hi : i+1 < fs.length) (ch : List (Coeff l)) (u : Memory) : Prop where
  entry : Input F u
  original : Installed M u
  layout : Resident d F fs.length
  current : SpineRise.Result d q fs (i+1) hi u
  child : Child F old ch u

variable {hi : i+1 < fs.length}

theorem Ascending.at_call (h : Ascending M d F old q fs i hi ch m)
    (call : Call F m a) : Ascending M d (F+9) old q fs i hi ch a := by
  have := call.high
  exact ⟨⟨by omega,call.free,call.clean⟩,call.metadata h.original,
    ⟨h.layout.high,h.layout.room.trans (Nat.le_add_right ..)⟩,
    call.current h.layout h.current,call.child h.child⟩

/-- The next invocation can overwrite the ten single-use descriptor ports. -/
structure Next (M : Metadata) (d : ℕ) (q : Fraction) (fs : List (Frame N)) (j : ℕ)
    (xs : List (Coeff k)) (v : Memory) : Prop where
  original : Installed M v
  ready : SpineRise.Ready d q fs j v
  data : ∃ G R, Input G v ∧ Resident d G fs.length ∧ Child G R xs v

theorem Ascending.next (h : Ascending M d F old q fs i hi ch m)
    (out : Output F G R m xs v) : Next M d q fs (i+1) xs v := by
  have := out.grows
  have := h.layout.room
  exact ⟨out.toRestored.metadata h.original,out.ready h.layout h.current.ready,
    G,R,out.next,⟨h.layout.high,by omega⟩,out.toChild⟩

/-- The ascending program counter and both descriptor words are handed
straight to the next reader, without a second decrement. -/
theorem Ascending.returned (h : Ascending M d F old q fs i hi ch s.mem)
    (out : Delivered H slot F s xs z) :
    Next M d q fs (i+1) xs z.mem ∧
    z.mem 205 = (N : ℤ) ∧ z.mem 217 = (top d (i+1) : ℤ) ∧ z.mem 218 = ((i+1 : ℕ) : ℤ) ∧
    z.mem 168 = (xs.length : ℤ) ∧ Prior F s.mem z.mem := by
  obtain ⟨_,_,result⟩ := out.2.2.1
  have next := h.next result
  exact ⟨next,next.ready.rank,next.ready.ptr,next.ready.count,result.count,result.saved.prior⟩

#print axioms Call.metadata
#print axioms Restored.metadata
#print axioms Call.current
#print axioms Output.ready
#print axioms Ascending.at_call
#print axioms Ascending.next
#print axioms Ascending.returned

end CVPRelease.RiseFrame
