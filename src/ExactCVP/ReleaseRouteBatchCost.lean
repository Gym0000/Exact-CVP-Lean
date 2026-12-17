import ExactCVP.ReleaseRouteBatchLaw

/-! # Exact clocks and logarithmic RAM charges

There are u equal record costs and one setup and termination cost.
Neither the magnitudes of old scratch words nor the numerical value
of the group count occurs in the rate.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteBatch
open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream
open Edge (ExactRun)

open RouteKeysRAM.Table (bitCount bitCount_eq)
open ScalarBounds (size_add size_mul)

def tickRate (j : ℕ) :=
  let l := Front.groupBits j
  (42+6*l) + (15+(j+1)*(17*l+21))

theorem ticks_eq (a : Batch) :
    ticks a = (42+6*a.l) + a.u*(15+(a.j+1)*(17*a.l+21)) := by
  rw [ticks, setupTicks, decodeTicks, TapeRAM.tape_ticks, (RouteTape.list_rate ..).1,
    Batch.len, a.stride_eq]
  ring

theorem ticks_le (a : Batch) : ticks a ≤ (a.u+1)*tickRate a.j := by
  rw [ticks_eq, Nat.succ_mul a.u, Nat.add_comm (42+6*a.l)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) (Nat.le_add_right _ _)

/-- Only binary lengths of the base, count and caller image are used. -/
def address (a : Batch) (n : ℕ) := bitCount a.p + bitCount a.u + bitCount n + a.stride + 3

def timeRate (j A : ℕ) := RouteTape.unitPrice (Front.groupBits j) j A * tickRate j

def timeBound (a : Batch) (n : ℕ) := (a.u+1)*timeRate a.j (address a n)

theorem time_formula (j A : ℕ) :
    timeRate j A = (1 + 3*A + ((j+1)*(2*(j+1)+1)+A+3)^2) *
      ((42+6*(2*(j+1))) + (15+(j+1)*(17*(2*(j+1))+21))) := rfl

theorem free_size (a : Batch) : a.free.size ≤ a.p.size + a.u.size + a.stride + 3 := by
  have tape : a.len.size ≤ a.stride+a.u.size :=
    size_mul (Setup.size_self a.stride) (le_refl a.u.size)
  have path : a.paths.size ≤ a.p.size + a.u.size + a.stride + 1 := by
    unfold Batch.paths
    apply size_add <;> omega
  have mark : a.marks.size ≤ a.p.size + a.u.size + a.stride + 2 := by
    unfold Batch.marks
    apply size_add <;> omega
  unfold Batch.free
  apply size_add <;> omega

theorem address_le (a : Batch) (n : ℕ) : addrBits (max a.window.hi n) ≤ address a n := by
  rw [a.top, RouteTape.max_bits, RouteTape.max_bits, address, bitCount_eq, bitCount_eq, bitCount_eq]
  change max (max a.stride.size a.free.size) n.size ≤ _
  have := free_size a
  have := Setup.size_self a.stride
  omega

theorem unit_le (a : Batch) (n : ℕ) :
    a.window.unit n ≤ RouteTape.unitPrice a.l a.j (address a n) :=
  TapeRAM.unitPrice_mono (address_le a n)

theorem cost_le (a : Batch) (n : ℕ) : a.window.unit n * ticks a ≤ timeBound a n := by
  refine (Nat.mul_le_mul (unit_le a n) (ticks_le a)).trans_eq ?_
  rw [timeBound, timeRate,Nat.mul_left_comm]

variable {P : Image} {s : CPU} {a : Batch} {out : a.Tape → CPU}

theorem Physical.time (r : Physical P s a out) (t : a.Tape) :
    (out t).time ≤ s.time + timeBound a P.length :=
  (r.call.time t).trans (Nat.add_le_add_left (cost_le ..) _)

theorem Physical.resources (r : Physical P s a out) :
    TapeRAM.PrefixSafe P s (ticks a) (timeBound a P.length) (writes a) := by
  intro i hi z hz
  obtain ⟨ok,fr,time,peak,space⟩ := r.call.prefix_resources i hi z hz
  have := cost_le a P.length
  exact ⟨ok,fr,by omega,by omega,by omega⟩

#print axioms ticks_le
#print axioms time_formula
#print axioms free_size
#print axioms address_le
#print axioms unit_le
#print axioms Physical.time
#print axioms tickRate
#print axioms timeBound
#print axioms ticks_eq
#print axioms cost_le
#print axioms Physical.resources

end CVPRelease.RouteBatch
