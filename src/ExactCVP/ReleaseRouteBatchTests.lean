import ExactCVP.ReleaseRouteBatchFixture

/-! # Relocated and charged executions with no supplied random data -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteBatch
open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream
open Edge (ExactRun)

namespace Tests
open LayerInit.Tests (caller initial)

theorem empty_run :
    let P := caller program 11
    let s := initial (memory blank (fun _ => -77)) 11
    ∃ z, execute P 54 s = PMF.pure z ∧ z.pc = 99 ∧ z.halted = false ∧
      z.mem 106 = 258 ∧ z.mem 113 = 258 ∧ z.mem 114 = 4 ∧ z.mem 116 = 0 ∧
      readback z.mem = [] ∧ z.mem 257 = -77 ∧ z.mem 258 = -77 := by
  intro P s
  have site : At P s.pc (code s.pc) := LayerInit.Tests.placed program 11
  obtain ⟨z,law,pc,live,base,ptr,N,B,read,keep,_⟩ :=
    empty (s := s) blank_valid blank_input rfl site rfl
  have hz : z ∈ (execute P (42+6*blank.l) s).support := by
    rw [law]
    exact (PMF.mem_support_pure_iff ..).mpr rfl
  rw [show (54 : ℕ) = 42+6*blank.l by decide]
  exact ⟨z,law,pc,live,base,ptr,N,B,read,
    (keep (42+6*blank.l) le_rfl z hz 257 (by decide)).trans (by rfl),
    (keep (42+6*blank.l) le_rfl z hz 258 (by decide)).trans (by rfl)⟩

/-- A nonempty shear, two 16-word rows, opposite physical and chronological
order, four full digits, two zero-length marks and zero quota. -/
theorem deep_run :
    let P := caller program 19
    let s := initial (memory deep deepHeap) 19
    ∃ z, z ∈ (execute P 452 s).support ∧ z.pc = 107 ∧ z.halted = false ∧
      z.mem 106 = 324 ∧ z.mem 113 = 328 ∧ z.mem 114 = 16 ∧ z.mem 116 = 0 ∧
      z.mem 324 = 116 ∧ z.mem 325 = 643 ∧ z.mem 326 = 314 ∧ z.mem 327 = 304 ∧
      readback z.mem = [116,643] ∧ z.mem 257 = -4 ∧ z.mem 303 = 1 ∧ z.mem 328 = -77 ∧
      z.time ≤ s.time + timeBound deep P.length := by
  intro P s
  have site : At P s.pc (code s.pc) := LayerInit.Tests.placed program 19
  rw [← deep_values.2.2.1]
  obtain ⟨out,r⟩ := placed (s := s) deep_valid deep_input rfl site
  have o := r.handoff deepTape
  have fr := r.frame deepTape
  exact ⟨out deepTape,r.call.physical (TapeRAM.tapeLaw_mem deepTape),r.call.pc _,r.call.live _,
    o.paths,o.free,o.groups,o.quota,(o.get (0 : Fin 2)).1,(o.get (1 : Fin 2)).1,(o.get (0 : Fin 2)).2,(o.get (1 : Fin 2)).2,
    o.read.trans deep_values.2.2.2,
    (high_frame fr (q := 257) (by decide) (by decide)).trans rfl,
    (high_frame fr (q := 303) (by decide) (by decide)).trans rfl,
    (high_frame fr (q := 328) (by decide) (by decide)).trans rfl,r.time _⟩

/-- A single supported run through both physical texts. Two equal route
words are kept as distinct occurrences and only the first match is emitted. -/
theorem clipped_run :
    let P := caller online 31
    let s := initial (memory root rootHeap) 31
    ∃ y z k, y ∈ (execute P 264 s).support ∧ y.pc = 119 ∧ readback y.mem = [2,2,3] ∧
      execute P k y = PMF.pure z ∧ z ∈ (execute P (264+k) s).support ∧
      z.pc = 1063 ∧ z.halted = false ∧ z.mem 212 = 1 ∧ z.mem 204 = 0 ∧
      z.mem 269 = 2 ∧ z.mem 270 = 2 ∧ z.mem 271 = 3 ∧
      cw (PeelRAM.readback 1 z.mem) = [1] ∧
      z.time ≤ s.time + root.onlineTime P.length s.pc := by
  intro P s
  have site : At P s.pc (onlineCode s.pc) := LayerInit.Tests.placed online 31
  rw [← root_values.2.2.1]
  obtain ⟨out,final,duration,r⟩ := online_placed (s := s) root_valid root_input rfl
    site
  have hz : final rootTape ∈ (execute P (ticks root+duration rootTape) s).support := by
    rw [r.toPhysical.resume]
    apply (PMF.mem_support_bind_iff ..).mpr
    refine ⟨rootTape,TapeRAM.tapeLaw_mem _,?_⟩
    rw [(r.peel rootTape).path.returned.span.run]
    exact (PMF.mem_support_pure_iff ..).mpr rfl
  have b := r.peel rootTape
  have keys := (r.stored root_valid rootTape).2
  refine ⟨out rootTape,final rootTape,duration rootTape,
    r.call.physical (TapeRAM.tapeLaw_mem _),r.call.pc _,
    (r.handoff rootTape).read.trans root_values.2.2.2,b.path.returned.span.run,hz,
    r.exit_pc _,b.path.returned.live,?_,?_,keys (0 : Fin 3),keys (1 : Fin 3),keys (2 : Fin 3),?_,r.time_le _⟩
  · rw [b.count,root_emit.2]; rfl
  · rw [b.left,root_emit.2]; rfl
  · exact (congrArg cw b.value).trans root_emit.1

#print axioms empty_run
#print axioms deep_run
#print axioms clipped_run

end Tests

end CVPRelease.RouteBatch
