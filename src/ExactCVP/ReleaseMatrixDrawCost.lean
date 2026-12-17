import ExactCVP.ReleaseMatrixDrawLaw

open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm (Memory State Program run run_add bits addressBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber

namespace CVPRelease.MatrixDraw

open ScalarBounds (size_add size_mul)

/-- The tape output is specified independently of the surrounding program.
Apply its charge theorem at the same PC with the suffix truncated. -/
theorem tape_local {P : Program} {s : State} {p L : ℕ} {W : Window}
    (high : 257 < p) (top : p+L ≤ W.hi) (args : TapeRAM.Args s.mem p L)
    (live : s.halted = false) (atTape : At P s.pc (TapeRAM.image TapeRAM.tapeText s.pc))
    (b : TapeRAM.Tape L) :
    (TapeRAM.tapeOut s b).time ≤ s.time + W.unit (s.pc+15)*TapeRAM.tapeTicks L := by
  have room : s.pc+15 ≤ P.length := Pilot.B.drawPlacement_end atTape (by decide)
  have short : At (P.take (s.pc+15)) s.pc (TapeRAM.image TapeRAM.tapeText s.pc) := by
    intro i hi
    rw [TapeRAM.image,LinftySVP.Algorithm.Structured.fragment_length,TapeRAM.tape_size] at hi
    rw [List.getElem?_take,ite_eq_left (show s.pc+i < s.pc+15 by omega)]
    exact atTape i hi
  have h := (TapeRAM.tape_run high top args live short).call.time b
  rwa [List.length_take,min_eq_left room] at h

/-- Only the bit lengths of the two placement parameters enter the bound. -/
def addressBound (n baseBits pcBits : ℕ) := baseBits + pcBits + 2*n + 8
def rate (n j baseBits pcBits : ℕ) :=
  let A := addressBound n baseBits pcBits
  1 + 3*A + Nat.pow (j+1+16+A+3) 2
def stepBound (n j : ℕ) := 30*(n*n) + 19*n + 5*j + 59
def timeBudget (n j baseBits pcBits : ℕ) :=
  rate n j baseBits pcBits * stepBound n j

theorem area_le (a : Params) : a.area ≤ a.cells :=
  Nat.mul_le_mul (Nat.le_add_right ..) (Nat.le_add_left ..)

theorem ticks_le (a : Params) : ticks a ≤ stepBound a.n a.j := by
  have := area_le a
  rw [ticks_eq,stepBound]
  unfold Params.cells at *
  omega

theorem next_bits (a : Params) : a.next.size ≤ a.p.size+2*a.n.size+4 := by
  have sq : a.cells.size ≤ 2*a.n.size := (size_mul le_rfl le_rfl).trans (by omega)
  have rect := (Nat.size_le_size (area_le a)).trans sq
  have mat : a.square.size ≤ a.p.size+2*a.n.size+1 := by
    unfold Params.square
    apply size_add <;> omega
  have diag : a.diag.size ≤ a.p.size+2*a.n.size+2 := by
    unfold Params.diag
    apply size_add <;> omega
  have raw : a.raw.size ≤ a.p.size+2*a.n.size+3 := by
    unfold Params.raw
    apply size_add <;> omega
  unfold Params.next
  apply size_add <;> omega

theorem address_le (a : Params) {pc k : ℕ} (hk : k ≤ 108) :
    addressBits (max a.window.hi (pc+k)) ≤ addressBound a.n a.p.size pc.size := by
  have data := next_bits a
  have := Setup.size_self a.n
  have code : (pc+k).size ≤ pc.size+8 := by
    have : k.size ≤ 7 := Nat.size_le.mpr (by omega)
    apply size_add <;> omega
  change (max a.next (pc+k)).size ≤ a.p.size+pc.size+2*a.n+8
  rcases le_total a.next (pc+k) with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

theorem unit_le (a : Params) {pc k : ℕ} (hk : k ≤ 108) :
    a.window.unit (pc+k) ≤ rate a.n a.j a.p.size pc.size :=
  TapeRAM.unitPrice_mono (L := a.j+1+16) (address_le a hk)

namespace Execution
variable {a : Params} {P : Program} {s w : State} {out : a.Tape → State}
    (e : Execution a P s w out)
include e

theorem time (b : a.Tape) :
    (out b).time ≤ s.time + timeBudget a.n a.j a.p.size s.pc.size := by
  let R := rate a.n a.j a.p.size s.pc.size
  have first := e.start.localSpan.time
  rw [setup_size] at first
  have first' : w.time ≤ s.time+R*20 := first.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (unit_le a (by decide))) _)
  have draw := tape_local e.high a.top e.start.value.writer e.start.live e.atBody.first b
  rw [e.start.pc,setup_size,Nat.add_assoc] at draw
  have draw' : (TapeRAM.tapeOut w b).time ≤ w.time + R*TapeRAM.tapeTicks a.area :=
    draw.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (unit_le a (by decide))) _)
  have last := (e.built b).localSpan.time
  rw [ShearMatrixRAM.text_size,e.writer.call.pc,e.start.pc,setup_size,
    Nat.add_assoc,Nat.add_assoc] at last
  have last' : (out b).time ≤ (TapeRAM.tapeOut w b).time + R*shearTicks a :=
    last.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (unit_le a (by decide))) _)
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left R (ticks_le a)) s.time)
  rw [ticks,Nat.mul_add,Nat.mul_add]
  omega

/-- All prefix costs hold for arbitrary stale storage, even if the caller
has not yet accounted for its own sparse memory in its recorded peak. -/
theorem resources :
    TapeRAM.PrefixSafe P s (ticks a) (timeBudget a.n a.j a.p.size s.pc.size) (writes a) := by
  intro i hi v hv
  obtain ⟨b,_,h⟩ := e.call.prefix_return hi hv
  have tm := (FasterSVP.RAM.run_mono _ _ _ _ h).1.trans (e.time b)
  have growth := TapeRAM.run_growth hv
  have baseline : TapeRAM.baseline v ≤ TapeRAM.baseline s +
      2*timeBudget a.n a.j a.p.size s.pc.size := by omega
  have pre := e.during hi hv
  exact ⟨pre.1,pre.2.1,tm,(le_max_left ..).trans baseline,(le_max_right ..).trans baseline⟩

end Execution

end CVPRelease.MatrixDraw
