import ExactCVP.ReleaseRouteBatchSegment

/-! # Empty batches, zero depth and zero quota -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteBatch
open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream
open Edge (ExactRun)

variable {P : Image} {s : CPU} {a : Batch}

theorem empty_layout (zero : a.u = 0) :
    a.len = 0 ∧ a.paths = a.p ∧ a.marks = a.p ∧ a.free = a.p ∧ ticks a = 42+6*a.l := by
  simp [ticks_eq,Batch.free,Batch.marks,Batch.paths,Batch.len,zero]

/-- Even for no arrivals the machine publishes the group count and both
pointers. There is a unique physical exit and no high word is written. -/
theorem empty (h : Valid a) (e : Input a s.mem) (live : s.halted = false)
    (installed : At P s.pc (code s.pc)) (zero : a.u = 0) :
    ∃ z : CPU, execute P (42+6*a.l) s = PMF.pure z ∧ z.pc = s.pc+88 ∧
      z.halted = false ∧ z.mem 106 = (a.p : ℤ) ∧ z.mem 113 = (a.p : ℤ) ∧
      z.mem 114 = (a.N : ℤ) ∧ z.mem 116 = (a.B : ℤ) ∧ readback z.mem = [] ∧
      (∀ i ≤ 42+6*a.l, ∀ v ∈ (execute P i s).support, ∀ q, 256 < q → v.mem q = s.mem q) ∧
      z.time ≤ s.time + timeBound a P.length := by
  obtain ⟨out,r⟩ := placed h e live installed
  obtain ⟨len,paths,_,free,duration⟩ := empty_layout zero
  let t : a.Tape := fun _ => false
  have only : out = fun _ => out t := by
    funext x
    apply congrArg out
    funext i
    have := i.isLt
    omega
  have law : execute P (ticks a) s = PMF.pure (out t) := by
    rw [r.law]
    exact (congrArg (CVP.Poisson.uniform a.Tape).map only).trans (PMF.map_const ..)
  have o := r.handoff t
  rw [← duration]
  refine ⟨out t,law,r.call.pc t,r.call.live t,o.paths.trans (congrArg Nat.cast paths),
    o.free.trans (congrArg Nat.cast free),o.groups,o.quota,?_,?_,r.time t⟩
  · rw [o.read, List.eq_nil_of_length_eq_zero ((a.records_length t).trans zero)]
    rfl
  · intro i hi v hv q hq
    exact r.preserve hi hv q hq (by omega)

theorem zero_depth (root : a.j = 0) :
    a.l = 2 ∧ a.N = 4 ∧ a.len = 3*a.u ∧ a.free = a.p+5*a.u ∧ ticks a = 54+70*a.u := by
  rw [ticks_eq, a.free_eq, Batch.len, a.stride_eq, Batch.N, Batch.l, root]
  simp [Front.groups, Front.groupBits, mul_comm]

/-- There is no bypass of the routing experiment at zero quota. -/
theorem zero_quota (h : Valid a) (e : Input a s.mem) (live : s.halted = false)
    (installed : At P s.pc (onlineCode s.pc)) (zero : a.B = 0) :
    ∃ out final duration, Online P s a out final duration ∧
      (∀ t, (final t).mem 212 = 0 ∧ (final t).mem 204 = 0 ∧
        PeelRAM.readback a.n (final t).mem = []) ∧
      (execute P (ticks a) s).map (fun z => readback z.mem) = routeLaw a := by
  obtain ⟨out,final,duration,r⟩ := online_placed h e live installed
  refine ⟨out,final,duration,r,?_,r.toPhysical.readback_law⟩
  intro t
  have none : a.result t = [] := by simp [Batch.result,zero]
  rw [(r.peel t).count,(r.peel t).left,(r.peel t).value,none,zero]
  exact ⟨rfl,rfl,rfl⟩

#print axioms empty_layout
#print axioms empty
#print axioms zero_depth
#print axioms zero_quota

end CVPRelease.RouteBatch
