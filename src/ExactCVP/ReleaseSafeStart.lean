import ExactCVP.ReleaseBranch
import ExactCVP.ReleaseInput
import ExactCVP.ReleaseRegime
import ExactCVP.ReleasePublicCopy
import ExactCVP.ReleaseSafeStartPlacement

/-!
# Collision-safe physical entry for CVP

* `fixed c` is the 192-instruction image at zero. `fixed_run` gives the two
  entry PCs, both live states, exact clocks, charges and the suffix law.
* `program c yes no` installs arbitrary Text continuations. `entry_run` stops
  before the chosen arm. `entry_append` handles arbitrary placement and clocks.
  `Entry.then_runs` continues with a certificate for the selected arm alone.
* `uniform` gives the same state for all continuation bodies with the same
  fallthrough size. `Entry.before_arm` excludes earlier continuation fetches.
* `Public.loader_split`, `move_prefix` and `Segment.protected` isolate the
  raw parser, bottom-tested copy and source-preserving intermediate states.
* `Public.breakpoint`, `Public.store_at` and `Public.high_write_iff` locate
  every table store. `Public.field_at` gives each word through dispatch.
* `Ready.observe`, `Ready.basis_pair`, `Ready.target_pair` and `Ready.zero_bank`
  read the table and the clean bank using the physical registers.
* `Public.prefix_bounds` and `Finished.prefix_bounds` apply to every supported
  observation up to dispatch and through the concrete prologues respectively.

For L input bits and N fields, the new table occupies [258+33L, 258+33L+N).
The move uses registers 6, 8 and 11 through 15. After the copy, registers
200 through 207 contain n, q, h, the table address, m, L, the first free
address and N. Register 30 holds the flag. At PC 192 registers 208 and 209
point to the matrix and target, and 210 holds the selected width.

The only schedule restriction is the rank gate's lower bound on the divisor
for positive rank. No independence or nonzero dimension is required by the
execution. Neither continuation implements a solver.
-/

namespace CVPRelease.SafeStart

open LinftySVP.Algorithm (Program run loadBits init execute space)
open LinftySVP.Algorithm.Structured (At fragment)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered.Main (Text ctl lowered)
open RSA.RAM.Lib (WordsAt)
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)

variable {m n : ℕ} {c : Schedule} {P : Program} {yes no : Text}

/-- Main dispatch theorem for caller-supplied continuations, from the public
initial state. The entire image is fixed before the input is supplied. -/
theorem entry_run (place : At P 0 (program c yes no)) (B : Basis m n) (t : Fin m → ℚ)
    (schedule : 0 < n → 100000 ≤ c.q) :
    let xs := cvpBits B t
    let b := endPC 0 yes no
    let k := entryTicks c m n xs.length
    ∃ z, Public P z c B t yes no k ∧
      run P k (init (loadBits xs)) = PMF.pure z ∧
      z.pc = armPC 0 no (Regime.main c n) ∧ z.halted = false ∧
      At P z.pc (fragment ctl (lowered (if Regime.main c n then yes else no)) z.pc) ∧
      Ready c B t z.mem ∧ WritePrefix P (init (loadBits xs)) k (Finset.range (free xs.length m n)) ∧
      k ≤ 30*xs.length + 114 ∧ z.time ≤ timeBound c b xs.length ∧ z.peak ≤ budget c b xs.length ∧
      ∀ fuel, execute P xs (k+fuel) = run P fuel z := by
  obtain ⟨z, h⟩ := start_exact B t schedule place
  exact ⟨z, h, h.law, h.pc, h.live, h.here, h.ready, h.writes, h.steps,
    h.cost.1, h.cost.2, h.execute_add⟩

/-- Concrete live execution, including the two distinct continuation blocks.
The suffix starts immediately at 192 in the same host and on the same clocks. -/
theorem fixed_run (suffix : Program) (B : Basis m n) (t : Fin m → ℚ)
    (schedule : 0 < n → 100000 ≤ c.q) :
    let H := fixed c ++ suffix
    let xs := cvpBits B t
    let k := entryTicks c m n xs.length
    let d := fixedTicks c m n xs.length
    ∃ z v, Finished H c B t k z v ∧
      execute H xs k = PMF.pure z ∧ z.pc = (if Regime.main c n then 186 else 178) ∧
      z.halted = false ∧ Ready c B t z.mem ∧
      execute H xs d = PMF.pure v ∧ v.pc = 192 ∧ v.halted = false ∧
      At H v.pc suffix ∧ Ready c B t v.mem ∧
      Pointers xs.length m n (initialWidth c n) v.mem ∧
      d ≤ 30*xs.length+122 ∧ v.time ≤ timeBound c 192 xs.length ∧
      space v.mem ≤ v.peak ∧ v.peak ≤ budget c 192 xs.length ∧
      ∀ fuel, execute H xs (d+fuel) = run H fuel v := by
  intro H xs k d
  have self := LinftySVP.Algorithm.Structured.At.self (fixed c ++ suffix)
  obtain ⟨z, v, h, first, pc, last, out, active, more⟩ := fixed_exact B t schedule self.left
  have hv : v ∈ (execute H xs d).support := by rw [last]; simp
  obtain ⟨_, _, _, well, peak, _⟩ := h.prefix_bounds le_rfl hv
  have tail := self.right
  rw [fixed_length, Nat.zero_add, ← h.arm.pc] at tail
  exact ⟨z, v, h, first, pc, h.entry.live, h.entry.ready,
    last, out, active, tail, h.ready, h.pointers, h.steps, h.time, well, peak, more⟩

/-- For a release schedule the same program works for every shape, including
the empty matrix. The stronger readback also keeps the original tagged tape. -/
theorem full_rank {ρ δ : ℝ} (fit : CVP.Parameters.Fits c ρ δ) (B : Basis m n) (t : Fin m → ℚ)
    (independent : LinearIndependent ℚ B.col) :
    ∃ k z v, Finished (fixed c) c B t k z v ∧
      CVPBase.RAM.Relocate.Saved (cvpBits B t) v.mem ∧
      WordsAt v.mem (v.mem 203).toNat (Input.fields B t) ∧ Guest.Clean (v.mem 206).toNat v.mem := by
  obtain ⟨k, z, v, h⟩ := fixed_placed B t (fun _ => fit.qmin)
    (LinftySVP.Algorithm.Structured.At.self (fixed c))
  refine ⟨k, z, v, h, h.saved (shape_of_independent independent), ?_, h.ready.zero_bank.2⟩
  rw [h.ready.base, Int.toNat_natCast]
  exact h.ready.table

end CVPRelease.SafeStart

#print axioms CVPRelease.Input.loader
#print axioms CVPRelease.Branch.branchText
#print axioms CVPRelease.SafeStart.moveCode
#print axioms CVPRelease.SafeStart.publishText
#print axioms CVPRelease.SafeStart.armPC
#print axioms CVPRelease.SafeStart.endPC
#print axioms CVPRelease.SafeStart.fixed
#print axioms CVPRelease.SafeStart.code
#print axioms CVPRelease.SafeStart.program
#print axioms CVPRelease.SafeStart.entryTicks
#print axioms CVPRelease.SafeStart.fixedTicks
#print axioms CVPRelease.SafeStart.Public.high_write_iff
#print axioms CVPRelease.SafeStart.Public.field_at
#print axioms CVPRelease.SafeStart.Public.clean_frontier
#print axioms CVPRelease.SafeStart.Public.prefix_bounds
#print axioms CVPRelease.SafeStart.Finished.prefix_bounds
#print axioms CVPRelease.SafeStart.long_clock
#print axioms CVPRelease.SafeStart.empty_clock
#print axioms CVPRelease.SafeStart.large_boundary
#print axioms CVPRelease.SafeStart.entry_placed
#print axioms CVPRelease.SafeStart.entry_run
#print axioms CVPRelease.SafeStart.fixed_run
#print axioms CVPRelease.SafeStart.full_rank
#print axioms CVPRelease.SafeStart.entry_append
#print axioms CVPRelease.SafeStart.empty_stores
