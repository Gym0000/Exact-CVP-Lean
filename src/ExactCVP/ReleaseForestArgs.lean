import ExactCVP.ReleaseFront
import ExactCVP.ReleaseRegime
import ExactCVP.ReleaseCover
import ExactCVP.ReleaseForestInput
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleaseRecPlan
import ExactCVP.ReleaseForestArgsChecks

/-!
# Runtime forest arguments and initial concatenation allocation

`text` is the fixed returning RAM fragment. Its eight inputs at 140–147
are the original rank, current rank, split, cap parameter, index, confidence,
first free address and mode bit. `execution` exposes the physical run at
any live host placement. `install_runs` gives the library judgment directly.
`exact_run` also works in a caller-selected pricing window.

`list_placed` and `emit_placed` use the public confidence settings.
`list_raw`, `auxiliary_emit` and `grow_step` identify the functional
continuations with the corresponding list and table computations.
`Handoff.arrays`, `Header.history`, `Header.execute`, `Header.prefix_fits`,
`Concat.append` and `link` give the buffer and composition rules.

The matrix and mark arrays are subsequent work. The initializer reserves
the ordered concatenation by moving the frontier, without touching any
high word. The footprint includes the compiler's control writes.

Build in this order, appending each suffix to ReleaseForestArgs.
Schedule, Exact, Text, Setup, Shape, Powers, Reserve, Run, Resources, Layout,
Batch, Calls, Recursion, Boundary, Continue, Outputs, Ports, Checks, then
this entry file.
-/

namespace CVPRelease.ForestArgs

open LinftySVP.Algorithm (bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

open LinftySVP.Algorithm (Program State run run_add space WellFormed step run_support_extend)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {P : Program} {s : State} {x : Args}

/-- Exactly one text image is needed at every placement. -/
theorem image_length (pc : ℕ) : (image pc).length = 87 := by
  rw [image, LinftySVP.Algorithm.Structured.fragment_length, text_size]

/-- Installed words written as the underlying integer formulas. -/
theorem Header.values {m : Mem} (h : Header x m) :
    let w := Regime.pad x.n
    let R := if x.aux then Cover.repetitions x.l w (x.b + Regime.logarithm x.n)
             else ForestInput.count x.n x.b
    let C := Front.cap x.a x.d w
    m 100 = x.d ∧ m 101 = ((x.l-15*x.d : ℕ) : ℤ) ∧
    m 102 = ((24*Regime.logarithm x.n*x.i-1 : ℕ) : ℤ) ∧
    m 103 = Front.arrivals x.l x.d w ∧ m 116 = C ∧ m 117 = 0 ∧
    m 118 = x.f ∧ m 119 = R ∧ m 113 = ((x.f+R*C*x.l : ℕ) : ℤ) :=
  ⟨h.split, h.suffix, h.inner, h.records, h.limit, h.used, h.base, h.remaining, h.free⟩

/-- A single live return at the physical successor. No upper bound on
the caller's PC, memory values, clock or initial peak is required. -/
theorem install (code : At P s.pc (image s.pc)) (live : s.halted = false)
    (raw : Raw s.mem) : ∃ z, Installed P s z := by
  obtain ⟨u, host⟩ := install_uniform live raw
  exact ⟨u, host P code⟩

/-- Public execution theorem from raw words. The loop cost is linear in
the length of 2n−1 and the exponents used in the three doubling loops.
Clock and peak charges are in the underlying sparse logarithmic RAM. -/
theorem execution (code : At P s.pc (image s.pc)) (live : s.halted = false)
    (raw : Raw s.mem) :
    let x := decode s.mem
    let k := 66 + 7*x.ell + 6*(x.arrivalExp+x.capExp+x.w)
    ∃ z, Installed P s z ∧
      run P k s = PMF.pure z ∧ z.pc = s.pc+87 ∧ z.halted = false ∧
      Handoff x s.mem z.mem ∧ PrefixIn text s.mem k writes ∧
      WritePrefix P s k writes ∧ SameOutside writes s.mem z.mem ∧
      bits (z.mem 113) ≤ 24*x.scale+1 ∧
      z.time ≤ s.time + 139904*(meter x s.pc)^3 ∧
      (∀ j ≤ k, ∀ u ∈ (run P j s).support,
        u.halted = false ∧ u.time ≤ s.time + timeBudget x s.pc ∧
        u.peak ≤ max s.peak (space s.mem) + 2*timeBudget x s.pc ∧
        SameOutside writes s.mem u.mem ∧ decode u.mem = x ∧
        ∀ i, 256 < i → u.mem i = s.mem i) ∧
      ∀ fuel, run P (k+fuel) s = run P fuel z := by
  intro x k
  obtain ⟨u, h⟩ := install code live raw
  rw [show k = ticks x from (ticks_eq x).symm]
  exact ⟨u, h, h.returned.law, h.returned.pc, h.returned.live, h.handoff, h.returned.pre,
    h.returned.written, h.returned.frame, h.frontier, h.time,
    fun _ hj _ hu => h.prefixes hj hu, h.resume⟩

#print axioms text
#print axioms image
#print axioms install
#print axioms execution
#print axioms Header.values

end CVPRelease.ForestArgs
