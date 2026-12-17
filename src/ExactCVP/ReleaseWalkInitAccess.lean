import ExactCVP.ReleaseWalkInitLaw

/-! # Sources of the instructions executed in the caller -/

namespace CVPRelease.WalkInit

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open TapeRAM (Call Ticket numberLaw numberLaw_mem)

open TapeRAM (Reads Accesses)

variable {N h p tape F base dst : ℕ} {H : Program} {s : State} {x : Block N}
  {ret : Ticket (Walk.multiplierBits N (height x)) → State}

/-- Sources of arithmetic, copies and conditional transfers outside the draw. -/
def directReads : Finset ℕ := {20, 21, 22, 204, 210, 214, 218, 240, 243, 256}

def reads (tape N h : ℕ) := directReads ∪ TapeRAM.multiplierReads tape N h

theorem prepare_image (pc : ℕ) : TapeRAM.image prepare pc =
    [.const 243 0, .add 202 210 243, .add 203 240 243, .add 20 240 243, .add 219 204 243,
     .const 21 0, .jmpPos 20 (pc+9), .const 256 1, .jmpPos 256 (pc+15),
     .const 22 2, .ediv 20 20 22, .const 22 1, .add 21 21 22, .const 256 1, .jmpPos 256 (pc+6),
     .const 22 1, .sub 241 240 22, .const 22 16, .ediv 242 214 22,
     .const 218 12, .add 218 21 218, .mul 218 22 218,
     .const 244 0, .const 245 0, .const 246 0, .const 247 0,
     .const 248 0, .const 249 0, .const 255 0] := rfl

theorem prepare_sources {pc : ℕ} {i : Instr} {m : Memory}
    (hi : i ∈ TapeRAM.image prepare pc) : Reads directReads m i := by
  rw [prepare_image] at hi
  revert i
  simp [Reads, TapeRAM.sources, directReads]

private theorem setup_access (a : Input s.mem x base dst tape p F)
    (live : s.halted = false) (placed : At H s.pc (TapeRAM.image prepare s.pc)) :
    Accesses H s (prepareTicks (height x)) directReads prepareWrites := by
  have top : 257 < F := a.tapeHigh.trans ((Nat.le_add_right ..).trans a.fits)
  obtain ⟨_, steps, _, _, pre⟩ := prepare_exact (room N (height x) p top) (Nat.succ_pos _) a.toArgs
  obtain ⟨_, _, _, ok, path⟩ := steps s rfl
  refine ⟨?_, pre H s rfl live placed⟩
  intro j hj v hv _ i fetch
  refine prepare_sources (Pilot.B.draw_local_fetch placed ?_ hj hv fetch)
  intro Q atQ y hy
  rw [(path Q live atQ _ le_rfl).run] at hy
  obtain rfl := (PMF.mem_support_pure_iff ..).mp hy
  exact ok live

theorem Run.access (e : Run H s x base dst tape p F ret) :
    Accesses H s (ticks N (height x)) (reads tape N (height x)) (writes tape N (height x)) := by
  obtain ⟨v, mid, draw, path⟩ := e.path
  have pre := setup_access e.input e.live e.placed.first
  have core : Accesses H v (TapeRAM.multiplierTicks N (height x))
      (TapeRAM.multiplierReads tape N (height x)) (TapeRAM.multiplierWrites tape N (height x)) :=
    ⟨path.multiplier.reads, path.multiplier.call.writes⟩
  have last (r : Ticket (Walk.multiplierBits N (height x))) :
      Accesses H (draw r) 1 directReads {215} := by
    have fetch : H[(draw r).pc]? = some (.add 215 20 243) := by
      rw [path.multiplier.call.pc, path.entry]
      exact (e.placed 81 (by rw [code_length]; decide)).trans rfl
    exact ⟨TapeRAM.atSteps_one fetch (by simp [Reads, TapeRAM.sources, directReads]),
      path.copyWrites r⟩
  refine TapeRAM.Accesses.join path.setup.run
    (pre.mono Finset.subset_union_left Finset.subset_union_left) ?_
  refine TapeRAM.Accesses.branch path.multiplier.call.law
    (core.mono Finset.subset_union_right
      (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right)) ?_
  exact fun r => (last r).mono Finset.subset_union_left
    (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right)

/-- Only the freshly generated tape can be an indirect source. In
particular the original signed tables are never machine inputs. -/
theorem Run.high_read (e : Run H s x base dst tape p F ret) {j i : ℕ} {u : State} {op : Instr}
    (hj : j < ticks N (height x)) (hu : u ∈ (run H j s).support)
    (fetch : H[u.pc]? = some op) (src : i ∈ TapeRAM.sources u.mem op) (hi : 258 ≤ i) :
    tape ≤ i ∧ i < tape + Walk.multiplierBits N (height x) ∧
    (i < base ∨ base + 3*(N*N) ≤ i) := by
  have live := (e.all_prefix hj.le hu).1
  have hin := e.access.1 j hj u hu live op fetch i src
  have gap := e.input.separate
  unfold apart at gap
  simp only [reads, directReads, TapeRAM.multiplierReads, TapeRAM.widthReads, TapeRAM.numberReads,
    TapeRAM.tapeReads, TapeRAM.packReads, TapeRAM.arguments, TapeRAM.descriptors,
    TapeRAM.writerRegs, Draw.writes, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    mem_rg] at hin
  omega

#print axioms Run.access
#print axioms Run.high_read

end CVPRelease.WalkInit
