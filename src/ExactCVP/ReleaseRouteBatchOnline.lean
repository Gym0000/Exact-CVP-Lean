import ExactCVP.ReleaseRouteBatchCost

/-! # Live composition with the chronological capped peel

The producer has fixed duration. PeelRAM has tape-dependent stopping
times. Its price has a uniform quota bound and a sharper bound using
only the returned count outside the per-row charge.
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

open RouteKeysRAM.Table (bitCount bitCount_eq maximum)

namespace Batch
variable (a : Batch)

/-- Maximum coefficient width computed purely from the original rows. -/
def coeffBits := maximum (List.ofFn fun i : Fin a.u =>
  (List.ofFn (a.X i)).foldr (fun z b => max (bitCount z.natAbs) b) 0)

def peelAddress (pc : ℕ) :=
  PeelRAM.addressRate (bitCount a.n) (bitCount a.j) (bitCount a.u) (bitCount a.B)
    (bitCount a.free) (bitCount (pc+88))

def peelRate (pc : ℕ) := PeelRAM.timeRate a.n a.j a.coeffBits a.stride
  (bitCount a.u) (a.l+1) (a.peelAddress pc)

def peelTicks := (a.u+a.B+1)*PeelRAM.tickRate a.n a.j a.stride

def onlineTicks := ticks a + a.peelTicks

def onlineTime (n pc : ℕ) := timeBound a n + (a.u+a.B+1)*a.peelRate pc

theorem fits (t : a.Tape) : Edge.FitsTable a.coeffBits (a.source t).X :=
  (a.source t).table.fits_coeff

theorem result_le (t : a.Tape) : (a.result t).length ≤ a.B := by
  rw [← a.online_eq t]
  exact PeelRAM.answer_le _ _

end Batch

variable {P : Image} {s y z : CPU} {a : Batch} {t : a.Tape} {k : ℕ}
  {out final : a.Tape → CPU} {duration : a.Tape → ℕ}

/-- One actual peel, together with the online identity on the original rows. -/
structure PeelExit (P : Image) (a : Batch) (t : a.Tape) (y z : CPU) (k : ℕ) : Prop where
  path : PeelRAM.Physical P (a.source t) a.B y z k
  value : PeelRAM.readback a.n z.mem = a.result t
  dest : z.mem 110 = (PeelRAM.dest (a.source t) a.B : ℤ)
  free : z.mem 115 = (PeelRAM.firstFree (a.source t) a.B : ℤ)
  count : z.mem 212 = ((a.result t).length : ℤ)
  left : z.mem 204 = ((a.B-(a.result t).length : ℕ) : ℤ)
  words : WordsAt z.mem (PeelRAM.dest (a.source t) a.B) (cw (a.result t))
  consumed : ∀ i < (a.result t).length, z.mem (PeelRAM.routes (a.source t) a.B+i) = 0

theorem peel_placed (entry : Handoff a t y.mem) (live : y.halted = false)
    (installed : At P y.pc (PeelRAM.code y.pc)) :
    ∃ z k, PeelExit P a t y z k := by
  obtain ⟨z,k,path,_,_,value,dest,free,count,left,words,_,zero,_⟩ :=
    PeelRAM.online_spec entry.valid entry.high entry.input entry.quota live installed
      (List.ofFn (a.item t)) (a.packed t) (a.depth t)
  exact ⟨z,k,⟨path,value,dest,free,count,left,words,zero⟩⟩

theorem PeelExit.ticks (r : PeelExit P a t y z k) : k ≤ a.peelTicks :=
  (PeelRAM.rates r.path (a.fits t) (a.route_size t)).1

theorem PeelExit.time (r : PeelExit P a t y z k) (pc : y.pc = s.pc+88) :
    z.time ≤ y.time + (a.u+(a.result t).length+1)*a.peelRate s.pc := by
  let b := a.source t
  let v := (PeelRAM.answer b a.B).length
  have bound : 2*b.u+v+b.j+1 ≤ (b.u+v+1)*(b.j+2) := by
    rw [Nat.mul_add _ b.j 2, Nat.succ_mul (b.u+v) b.j]
    omega
  have work : k ≤ (b.u+v+1)*PeelRAM.tickRate b.n b.j b.table.pathBits := by
    rw [PeelRAM.tickRate, ← Nat.mul_assoc]
    exact r.path.ticks_actual.trans (Nat.mul_le_mul_right _ bound)
  have cost : z.time ≤ y.time + (b.u+v+1)*PeelRAM.timeRate b.n b.j b.table.coeffBits
      b.table.pathBits b.u.size b.N.size (PeelRAM.address b a.B y.pc) := by
    have unit := PeelRAM.unit_le b a.B y.pc
    rw [PeelRAM.priceCap,bitCount_eq,bitCount_eq] at unit
    rw [PeelRAM.timeRate, Nat.mul_left_comm (b.u+v+1)]
    exact r.path.returned.span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul unit work) _)
  have rate := (PeelRAM.rate_upper (n := b.n) (j := b.j) (i := b.u.size)
    (g := b.N.size) (A := PeelRAM.address b a.B y.pc)
    (le_refl b.table.coeffBits) (b.table.pathBits_le (a.route_size t))).2
  refine (cost.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ rate) _)).trans_eq ?_
  have eq : v = (a.result t).length := congrArg List.length (a.online_eq t)
  rw [eq,pc,Batch.peelRate,bitCount_eq,← a.groups_size]
  rfl

/-- State and time may depend on the entire tape. No padding instructions
are executed after a shorter branch. -/
structure Online (P : Image) (s : CPU) (a : Batch) (out final : a.Tape → CPU)
    (duration : a.Tape → ℕ) : Prop extends Physical P s a out where
  peel : ∀ t, PeelExit P a t (out t) (final t) (duration t)

theorem online_placed (h : Valid a) (e : Input a s.mem) (live : s.halted = false)
    (installed : At P s.pc (onlineCode s.pc)) :
    ∃ out final duration, Online P s a out final duration := by
  obtain ⟨out,r⟩ := placed h e live installed.first
  have site (t : a.Tape) : At P (out t).pc (PeelRAM.code (out t).pc) := by
    rw [r.call.pc]
    exact installed.second
  choose final duration peel using fun t => peel_placed (r.handoff t) (r.call.live t) (site t)
  exact ⟨out,final,duration,r,peel⟩

theorem Online.time_actual (r : Online P s a out final duration) (t : a.Tape) :
    (final t).time ≤ s.time + timeBound a P.length +
      (a.u+(a.result t).length+1)*a.peelRate s.pc :=
  ((r.peel t).time (r.call.pc t)).trans (Nat.add_le_add_right
    (r.toPhysical.time t) _)

theorem Online.time_le (r : Online P s a out final duration) (t : a.Tape) :
    (final t).time ≤ s.time + a.onlineTime P.length s.pc := by
  rw [Batch.onlineTime, ← Nat.add_assoc]
  exact (r.time_actual t).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_left (a.result_le t) _) _)) _)

#print axioms Batch.fits
#print axioms Batch.result_le
#print axioms PeelExit.ticks
#print axioms PeelExit.time
#print axioms Batch.peelRate
#print axioms Batch.onlineTime
#print axioms Batch.onlineTicks
#print axioms peel_placed
#print axioms online_placed
#print axioms Online.time_actual
#print axioms Online.time_le

end CVPRelease.RouteBatch
