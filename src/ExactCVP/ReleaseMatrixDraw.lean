import ExactCVP.ReleaseShearMatrixRAM
import ExactCVP.ReleaseTapeRAM
import ExactCVP.ReleaseLayerInit
import ExactCVP.ReleaseMatrixDrawBoundary

/-!
# A charged matrix draw at the start of an original-rank tree

Place `code pc` at the live caller's PC. The only required words are
100, 101, 102 and 113, containing d, m, j and the free address p ≥ 258.
The fixed 108-instruction image computes its descriptors, calls
`TapeRAM.tapeText`, then calls `ShearMatrixRAM.text` at level j+1.

For n = 15*d+m and L = 15*d*m, the half-open regions have the following
bases, lengths and persistent registers.

* The tagged tape begins at p, has length L and is addressed by 117.
* The integer shear begins at p+L, has length n*n and is addressed by 118.
* Its diagonal follows, has length n and is addressed by 119.
* The raw row-major binary matrix follows, has length L and is addressed by 105.
* Register 113 returns p+2*L+n*n+n. No region needs padding.

`release` and `spec` give the physical return contract. `Contract.stages`
exposes both deterministic Compose.Runs witnesses and the actual tape run.
`Contract.charged` counts random opcodes and sums instruction prices on the
same trace. `Contract.state_mass` and `Contract.readback_mass` also cover
impossible states and inconsistent arrays. `independent` composes after
a random segment. `linked` composes before a placed continuation.

`twice_placed` gives two successive draws. `middle_placed` and `root_placed`
are optional adjacent clients with the layer's extra batch inputs. Neither
client requires a matrix input. `layer_prefix` covers the initialization loop.

Compile the files with suffixes Code, Setup, Place, Run, Read, Law, Cost,
Trace, Coins, Compose, Layer, Clients, Spec, Pair, Tests and Boundary in
order, followed by this file.
-/

open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm (Memory State Program run run_add bits addressBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber

namespace CVPRelease.MatrixDraw

open scoped ENNReal

variable {a : Params} {P : Program} {s : State} {ret : a.Matrix → State}

/-- The single matrix label, the four actual array reads, and the complete
return state (including the clock and peak) have this joint law. -/
theorem Contract.observed_exit (h : Contract a P s ret) :
    (run P (ticks a) s).map (fun z =>
      (readMatrix a.d a.m z,readback a.d a.m z,z)) =
    (law a.d a.m).map (fun M => (M,material a.d a.m a.j M,ret M)) := by
  rw [h.physical,PMF.map_comp]
  apply congrArg (PMF.map · (law a.d a.m))
  funext M
  exact Prod.ext (h.drawn.resident M).read (Prod.ext (h.drawn.resident M).joint rfl)

/-- Reading the matrix in the actual returned CPU supplies the label
of the charged segment. -/
theorem Contract.segment_read (h : Contract a P s ret) :
    Flow.Segment P s (ticks a)
      ((run P (ticks a) s).map fun z => Flow.Exit.mk (readMatrix a.d a.m z) z (ticks a)) := by
  rw [h.physical,PMF.map_comp]
  have eq : (fun z => Flow.Exit.mk (readMatrix a.d a.m z) z (ticks a)) ∘ ret =
      fun M => Flow.Exit.mk M (ret M) (ticks a) := by
    funext M
    simp only [Function.comp_apply,(h.drawn.resident M).read]
  rw [eq]
  exact h.segment

/-- Explicit four-word entry. The primary contract needs no input matrix,
scale, caller invariant on counters or assumptions about scratch or high data. -/
theorem release {d m j p : ℕ} (dim : s.mem 100 = (d : ℤ)) (cols : s.mem 101 = (m : ℤ))
    (level : s.mem 102 = (j : ℤ)) (free : s.mem 113 = (p : ℤ)) (high : 258 ≤ p)
    (live : s.halted = false) (installed : At P s.pc (code s.pc)) :
    let a : Params := ⟨d,m,j,p⟩
    ∃ ret, Contract a P s ret ∧
      Flow.Segment P s (ticks a) (TapeRAM.exits (CVP.Poisson.uniform (Maps (15*d) m)) ret (ticks a)) ∧
      (run P (ticks a) s).map (readback d m) =
        (CVP.Poisson.uniform (Maps (15*d) m)).map (material d m j) ∧
      (∀ M, (run P (ticks a) s).map (readMatrix d m) M = ((2 : ℝ≥0∞)^(15*d*m))⁻¹) ∧
      ∀ M, (ret M).mem 105 = ((p+15*d*m+a.n*a.n+a.n : ℕ) : ℤ) ∧
        (ret M).mem 113 = ((p+2*(15*d*m)+a.n*a.n+a.n : ℕ) : ℤ) ∧
        Resident a M (ret M).mem ∧ Kept a s.mem (ret M).mem ∧
        (ret M).time ≤ s.time + timeBudget (15*d+m) j p.size s.pc.size := by
  intro a
  obtain ⟨ret,h⟩ := spec (a := a) high ⟨dim,cols,level,free⟩ live installed
  refine ⟨ret,h,h.segment,h.joint,h.matrix_mass,fun M => ?_⟩
  have r := h.drawn.resident M
  exact ⟨r.pointers.matrix,r.pointers.free.trans (congrArg Nat.cast a.next_eq),
    r,(h.returned M).2.2.2.2.2⟩

#print axioms shapeOps
#print axioms argOps
#print axioms saveOps
#print axioms setup
#print axioms body
#print axioms text
#print axioms code
#print axioms withRoot
#print axioms withMiddle
#print axioms twice
#print axioms Params.request
#print axioms Params.window
#print axioms Params.next
#print axioms ticks
#print axioms shearTicks
#print axioms flipCost
#print axioms encode
#print axioms readWords
#print axioms snapshot
#print axioms material
#print axioms readOld
#print axioms stepBound
#print axioms timeBudget
#print axioms Tests.caller

#print axioms Params.top
#print axioms setup_size
#print axioms text_size
#print axioms middle_size
#print axioms root_size
#print axioms shear_ticks
#print axioms mem_setup
#print axioms shape_ok
#print axioms arg_ok
#print axioms save_ok
#print axioms Args.frame
#print axioms Stage.runs
#print axioms Pointers.frame
#print axioms writer_frame
#print axioms Execution.handover
#print axioms Execution.output
#print axioms Execution.during
#print axioms Execution.returned
#print axioms encode_eq
#print axioms bit_value
#print axioms material_injective
#print axioms Output.resident
#print axioms Resident.tape
#print axioms law_apply
#print axioms law_mem
#print axioms mass
#print axioms Execution.resident
#print axioms Execution.matrix
#print axioms Execution.tagged
#print axioms Execution.injective
#print axioms Execution.matrix_probability
#print axioms Execution.joint_probability
#print axioms Execution.readback_mass
#print axioms Execution.state_mass
#print axioms area_le
#print axioms next_bits
#print axioms unit_le
#print axioms Path.support
#print axioms Path.take
#print axioms Path.drop
#print axioms path_of_charges
#print axioms Uses.seq
#print axioms Uses.append
#print axioms Uses.single
#print axioms Uses.nontrivial
#print axioms Uses.pure_prefix
#print axioms Uses.of_steps
#print axioms Uses.edge
#print axioms Uses.after_bit
#print axioms Uses.loop
#print axioms Uses.tape
#print axioms Drawn.call
#print axioms Drawn.result
#print axioms Drawn.resident
#print axioms Drawn.segment
#print axioms Drawn.during
#print axioms Drawn.next
#print axioms Drawn.then_segment
#print axioms Drawn.contract
#print axioms Batch.Ready.valid
#print axioms Resident.frame
#print axioms compose_layer
#print axioms Contract.later
#print axioms Pair.physical
#print axioms Tests.installed
#print axioms Tests.input
#print axioms Tests.stale
#print axioms Tests.lastWords
#print axioms Tests.atom
#print axioms Tests.layer_input
#print axioms Tests.layer_ready
#print axioms code_length
#print axioms setup_clean
#print axioms Params.layout
#print axioms Params.next_eq
#print axioms ticks_eq
#print axioms mem_writes
#print axioms keep
#print axioms setup_exact
#print axioms setup_runs
#print axioms place
#print axioms follow
#print axioms handoff
#print axioms build
#print axioms execute
#print axioms prefixIn
#print axioms Execution.shear_prefix
#print axioms Execution.deterministic
#print axioms decode_encode
#print axioms encode_decode
#print axioms Resident.read
#print axioms Resident.binary
#print axioms Resident.copies
#print axioms Resident.joint
#print axioms law_encode
#print axioms Execution.matrixCall
#print axioms Execution.segment
#print axioms Execution.joint
#print axioms Execution.support
#print axioms Execution.resume
#print axioms tape_local
#print axioms address_le
#print axioms ticks_le
#print axioms Execution.time
#print axioms Execution.resources
#print axioms Execution.coins
#print axioms Execution.charges
#print axioms placed
#print axioms linked
#print axioms independent
#print axioms Drawn.layer
#print axioms layer_prefix
#print axioms middle_placed
#print axioms root_placed
#print axioms Contract.stages
#print axioms Contract.matrix_mass
#print axioms Contract.readback_mass
#print axioms Contract.state_mass
#print axioms Contract.observed_exit
#print axioms Contract.segment_read
#print axioms spec
#print axioms release
#print axioms twice_placed
#print axioms Pair.earlier
#print axioms Pair.segment
#print axioms Pair.joint
#print axioms Pair.coins
#print axioms Tests.check
#print axioms Tests.empty_run
#print axioms Tests.noRows
#print axioms Tests.noCols
#print axioms Tests.levelOne
#print axioms Tests.lastBit
#print axioms Tests.zeroMatrix
#print axioms Tests.repeat_draw
#print axioms Tests.wide
#print axioms Tests.rootZero
#print axioms Tests.middleEmpty

end CVPRelease.MatrixDraw
