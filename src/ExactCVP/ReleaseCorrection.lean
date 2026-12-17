import ExactCVP.ReleaseInput
import ExactCVP.ReleaseLists
import CVP.ResidentList
import CVP.ResidentLoop
import Mathlib
import ExactCVP.ReleaseCorrectionBoundary

/-!
# Resident capped correction on the public RAM

* `code` is the translated 120-instruction fragment. Use `placed_run` with
  the counter already set and `addressable` to choose the duration and
  output memory independently of placement and clocks.
* `once` prepends the four-instruction `refill` Text. It accepts the original
  nine-word header and consumes register 28 as a caller-saved argument.
* `caller` saves and restores register 28 in a tenth word, immediately after
  the counter. Use `run_caller` for one invocation, `caller_addressable` for
  arbitrary placement, and `Called.then_call` to insert a certified writer.
* `padded` witnesses the layout for any input. `padded_run` gives all sizes
  in the original parameters. The caller starts with resident cleared data.
  The final point exists on exhaustion but its result tag rejects it.
-/

namespace CVPRelease.Correction

open LinftySVP.Algorithm (Program State Memory run WellFormed space)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Layered (AtSteps)
open CVP.ResidentFuel (result)
open CVP.ResidentRound (point)
open CVP.FixedMoves (walk correct)
open CVP.ResidentPack (coeffWidth)
open CVPBase.Distance.Rows (Layout)

variable {m n base cp up cap k g v A : ℕ} {l : Layout} {s z : State} {P : Program}
    {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c : Fin n → ℤ}
    {us : List (Fin n → ℤ)}

/-- Summary with the actual deterministic run, output, full frame and
charged resource bounds on all supported prefixes. -/
structure Execution (P : Program) (s : State) (B : Matrix (Fin m) (Fin n) ℚ)
    (t : Fin m → ℚ) (c : Fin n → ℤ) (us : List (Fin n → ℤ)) (l : Layout)
    (base cp up cap k : ℕ) (z : State) (cells g v A : ℕ) : Prop where
  segments : Called P s B t c us l base cp up cap k z
  law : run P k s = PMF.pure z
  pc : z.pc = s.pc + 132
  live : z.halted = false
  well : WellFormed z
  tag : z.mem 3 = if (correct B t us cap c).1 = none then -1 else 0
  outcome : result n cp z.mem = (correct B t us cap c).1
  current : point n cp z.mem = walk B t us c cap
  remaining : z.mem (base+count us+8) = ↑(cap-(correct B t us cap c).2)
  permanent : z.mem 28 = ↑cap
  next : Ready B t (walk B t us c cap) us l base cp up z.mem
  registers : ∀ i, 18 ≤ i → i < 28 → z.mem i = s.mem i
  descriptor : ∀ j ≤ 7, z.mem (base+count us+j) = s.mem (base+count us+j)
  writes : WritePrefix P s k (Finset.range (cp+n))
  frame : SameOutside (Finset.range (cp+n)) s.mem z.mem
  steps : k ≤ scans m n (count us) cap + 12
  time : z.time ≤ s.time + timeBound m n (count us) cap g v A
  peak : z.peak ≤ max s.peak (space s.mem) + 2*(z.time-s.time)
  operands : AtSteps P k s (Access cells (4 * price (width m n cap g v A)))
  addresses : PrefixBounds P s k cells (4 * price (width m n cap g v A))
  resume : ∀ j, run P (k+j) s = run P j z

/-- The high frame, both counters and live status hold at every supported
intermediate state. The zeroth state may start with an understated peak. -/
theorem Execution.during {D j : ℕ} {y : State}
    (r : Execution P s B t c us l base cp up cap k z D g v A)
    (le : j ≤ k) (hy : y ∈ (run P j s).support) :
    y.halted = false ∧ s.time ≤ y.time ∧ y.time ≤ s.time + timeBound m n (count us) cap g v A ∧
      y.peak ≤ max s.peak (space s.mem) + 2*timeBound m n (count us) cap g v A ∧
      SameOutside (Finset.range (cp+n)) s.mem y.mem := by
  obtain ⟨w, hw, rest⟩ := LinftySVP.Algorithm.run_support_extend P s y le hy
  rw [r.law, PMF.mem_support_pure_iff] at hw
  subst w
  obtain ⟨time, peak⟩ := FasterSVP.RAM.run_mono P _ y z rest
  have start := (FasterSVP.RAM.run_mono P _ s y hy).1
  have pay := r.time
  have top := r.peak
  have bound : y.peak ≤ max s.peak (space s.mem) + 2*timeBound m n (count us) cap g v A := by
    omega
  refine ⟨?_, start, time.trans pay, bound, r.writes.frame j le y hy⟩
  · cases stop : y.halted with
    | false => rfl
    | true =>
      rw [LinftySVP.Algorithm.run_halted P _ _ stop, PMF.mem_support_pure_iff] at rest
      have live := r.live
      rw [rest, stop] at live
      contradiction

theorem Called.execution {cells : ℕ} (r : Called P s B t c us l base cp up cap k z)
    (h : Ready B t c us l base cp up s.mem) (words : Words B t g)
    (coeff : coeffWidth c us ≤ v) (addr : addressLength s.pc m n (count us) l cp up ≤ A)
    (fit : extent m n (count us) l cp up ≤ cells) :
    Execution P s B t c us l base cp up cap k z cells g v A := by
  obtain ⟨steps, _, time, access⟩ := r.bounds h words coeff addr
  have all : AtSteps P k s (Access cells (4 * price (width m n cap g v A))) :=
    fun a ha y hy live i get => (access a ha y hy live i get).mono fit le_rfl
  exact ⟨r, r.law, r.pc, r.live, r.well, r.result_eq.2.1, r.result_eq.1,
    r.current, r.result_eq.2.2, r.permanent, r.next h.room, r.registers, r.descriptor,
    r.writes, r.frame, steps, time, r.peak, all, prefix_of_access all, r.resume⟩

/-- No size witnesses, initialization, rank condition or cap-cell premise.
The caller owns register 28 and supplies the actual resident layout. -/
theorem run_caller (place : At P s.pc (caller s.pc)) (live : s.halted = false)
    (h : Ready B t c us l base cp up s.mem) (room : base+count us+9 < l.coeff)
    (reg : s.mem 28 = ↑cap) :
    ∃ k z, Execution P s B t c us l base cp up cap k z
      (extent m n (count us) l cp up) (Spec.cvpBits B t).length (coeffWidth c us)
      (addressLength s.pc m n (count us) l cp up) := by
  obtain ⟨k, z, r⟩ := caller_run place live h room reg
  exact ⟨k, z, r.execution h (wire_words B t) le_rfl le_rfl le_rfl⟩

/-- An explicit dense extent, linear in the move count, sufficient even
for transient indirect reads and the two control words. -/
def cells (m n N : ℕ) := 40 + N + (2*N+3)*n + m*n + m

/-- Existence of a resident image with both old words prescribed, and a
uniform duration and return memory for every user of that image. -/
theorem padded_run (B : Matrix (Fin m) (Fin n) ℚ) (t : Fin m → ℚ) (c : Fin n → ℤ)
    (us : List (Fin n → ℤ)) (cap : ℕ) (dirty spill : ℤ) :
    let N := count us
    let l := CVP.ResidentPack.layout m n (N+1)
    let cp := CVP.ResidentPack.cp n (N+1)
    let up := CVP.ResidentPack.up m n (N+1)
    let D := cells m n N
    ∃ u : Memory, Ready B t c us l 30 cp up u ∧ u 28 = ↑cap ∧ u (30+N+8) = dirty ∧
      u (30+N+9) = spill ∧ ∃ k out, Uniform caller u (fun P s j z =>
        Execution P s B t c us l 30 cp up cap j z D (Spec.cvpBits B t).length
          (coeffWidth c us) (max (s.pc+132) D).size) k out := by
  intro N l cp up D
  obtain ⟨u, h, room, reg, old, slot⟩ := padded B t c us cap dirty spill
  obtain ⟨k, out, all⟩ := caller_addressable h room reg
  refine ⟨u, h, reg, old, slot, k, out, fun s mem live => ?_⟩
  obtain ⟨z, data, hosts⟩ := all s mem live
  exact ⟨z, data, fun Q place => (hosts Q place).execution (mem.symm ▸ h)
    (wire_words B t) le_rfl (padded_address ..) (padded_extent ..)⟩

/-- For a list of actual calls, the accepted records in occurrence order
are precisely the survivors used in the geometric list construction. -/
theorem survivors {roots : List (Fin n → ℤ)} {states : List State}
    (calls : List.Forall₂ (fun x y => ∃ s k, Called P s B t x us l base cp up cap k y)
      roots states) :
    states.filterMap (fun z => result n cp z.mem) = CVP.NearTable.survivors B t us roots cap := by
  unfold CVP.NearTable.survivors
  induction calls with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨_, _, r⟩ := h
    rw [List.filterMap_cons, List.filterMap_cons, r.result_eq.1, ih]

end CVPRelease.Correction

#print axioms CVPRelease.Correction.code
#print axioms CVPRelease.Correction.ops
#print axioms CVPRelease.Correction.transfer
#print axioms CVPRelease.Correction.part
#print axioms CVPRelease.Correction.save
#print axioms CVPRelease.Correction.refill
#print axioms CVPRelease.Correction.restore
#print axioms CVPRelease.Correction.once
#print axioms CVPRelease.Correction.caller
#print axioms CVPRelease.Correction.placed_run
#print axioms CVPRelease.Correction.addressable
#print axioms CVPRelease.Correction.refill_runs
#print axioms CVPRelease.Correction.once_run
#print axioms CVPRelease.Correction.caller_addressable
#print axioms CVPRelease.Correction.run_caller
#print axioms CVPRelease.Correction.padded_run
#print axioms CVPRelease.Correction.Called.then_call
#print axioms CVPRelease.Correction.survivors
#print axioms CVPRelease.Correction.double_call
#print axioms CVPRelease.Correction.Execution.during
