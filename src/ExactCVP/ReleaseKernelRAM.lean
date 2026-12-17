import ExactCVP.ReleaseNetTape
import ExactCVP.ReleasePivot
import ExactCVP.ReleaseMatVec
import RSA.RAM.Lib.Scalar.Bezout
import ExactCVP.ReleaseKernelRAMTests

/-!
# Resident kernel change for rectangular preparation

Use `convert` for a returning fragment and `convert_placed` for an actual
caller. Both take the four descriptors and residue words in `Input`, and
the two high disjoint ranges in `Layout`. No initial value is specified
for the destination, flag, temporary registers or control cell.

The fixed `code` scans downwards, retaining the smallest nonzero index.
It calls `Scalar.bezCore` once, including on the sentinel pair (1, P).
A failed gcd or zero rank skips the whole matrix loop. On success the
flat countdown writes each signed word directly in its final location.
Register 227 holds the pivot index until the final flag assignment.

* `prepare_run` exposes the projection of `Rect.prepare` with a static frame.
* `machine` uses the smaller frame `scratch` on rejection.
* `placed` and `placed_polynomial` expose the complete `Returned` contract.
* `empty_run`, `nonunit_run`, `zero_run`, `modulus_one_run` and `unit_run`
  give the individual cases. See `Tests` for concrete boundary instances.
-/

namespace CVPRelease.KernelRAM

open LinftySVP.Algorithm (Memory Program State addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered.Main
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open GDD.External.GFH (Residues)

variable {m n P p q : ℕ} {W : Window} {s u : Memory} {z : Residues n P}

/-- On the rejected branch no destination value is used, and the full
destination interval still holds its entry contents. -/
def Result (q : ℕ) (s : Memory) (A : Spec.Basis m n) (z : Residues n P) (u : Memory) : Prop :=
  match Rect.prepare A z with
  | none => u 227 = 0 ∧ SameOutside scratch s u ∧ ∀ a ∈ rg q (n*n), u a = s a
  | some (D, _) => u 227 = 1 ∧ Stored u q D ∧ WordsAt u q (zm D)

theorem result_of_output (A : Spec.Basis m n) (l : Layout W p q n)
    (out : Output q (change z) u) (fr : SameOutside (footprint q (change z)) s u) :
    Result q s A z u := by
  rw [← prepare_projection A] at out fr
  unfold Result
  cases eq : Rect.prepare A z with
  | none =>
    rw [eq] at out fr
    refine ⟨out,fr,fun a ha => fr a ?_⟩
    change a ∉ scratch
    have := l.dstHigh
    rw [mem_rg] at ha
    rw [mem_scratch]
    omega
  | some pair =>
    obtain ⟨D,Q⟩ := pair
    rw [eq] at out
    change Output q (some D) u at out
    exact ⟨out.1,out.2,out.words⟩

/-- The retained matrix for any rational query basis. The basis is a
specification parameter and occupies no machine words. -/
theorem convert (A : Spec.Basis m n) (hp : 0 < P) (l : Layout W p q n)
    (h : Input p q z s) (hw : 3*P.size+2 ≤ W.width) :
    Runs W code s (24*n*n + 9*n + 30*P.size + 39) (writes q n) (Result q s A z) := by
  let : NeZero P := ⟨hp.ne'⟩
  exact (machine l h hw).mono (footprint_sub ..) (ticks_eq ..).le
    (fun _ fr out => result_of_output A l out fr)

/-- No placement assumptions outside the fragment. The bound uses the
largest address limit needed for the data and the return PC. -/
theorem convert_placed {B : Program} {t : State} (hp : 0 < P) (l : Layout W p q n)
    (h : Input p q z t.mem) (live : t.halted = false) (loc : At B t.pc (program t.pc)) :
    ∃ v k, Returned (sized W P.size) (t.pc+97) B t v p q z k ∧
      v.time ≤ t.time + bitTime n P.size (addressBits (max W.hi (t.pc+97))) ∧
      ∀ {rows : ℕ} (A : Spec.Basis rows n), Result q t.mem A z v.mem := by
  let : NeZero P := ⟨hp.ne'⟩
  obtain ⟨v,k,ret,time,_⟩ := placed_polynomial l h live loc le_rfl
  refine ⟨v,k,ret,time,fun A => result_of_output A l ret.output ?_⟩
  exact ret.frame k le_rfl v (by rw [ret.execution, PMF.mem_support_pure_iff])

#print axioms code
#print axioms program
#print axioms readChange
#print axioms choice
#print axioms gate
#print axioms matrix
#print axioms change
#print axioms ticks
#print axioms bitTime
#print axioms width
#print axioms code_size
#print axioms deterministic
#print axioms ticks_eq
#print axioms machine
#print axioms prepare_run
#print axioms placed
#print axioms placed_polynomial
#print axioms convert
#print axioms convert_placed

end CVPRelease.KernelRAM
