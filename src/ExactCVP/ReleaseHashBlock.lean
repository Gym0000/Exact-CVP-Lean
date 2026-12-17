import ExactCVP.ReleaseBlockABI
import ExactCVP.ReleaseWalk
import ExactCVP.ReleaseHashBlockExamples

/-!
# Fixed RAM generator for signed minimum queries

* `program` is a closed 68-instruction returning text. `code pc` resolves
  the loop transfers for an arbitrary caller.
* `runs` uses the raw descriptor, interval and input-size hypotheses.
  `fields_runs` takes the same bounds in `Layout` and `Widths`.
  `runs_of_bounds` chooses a sufficient window from the two intervals.
* `program_exact` and `program_prefix` include the physical write prefix
  for exactly 23 + 46 P² steps. `charged_placed` gives the host execution,
  prefix bounds, return PC, time charge and memory frame at every step.
* `program_stream_runs` hands the returned registers and integer array to
  the wire encoder, including its public ZWT interface for canonical tests.
* `Boundary` checks both orders of adjacent buffers, signed Euclidean
  hashing, independent padding, transposition and an actual encoder handoff.

The output occupies one dimension word and three row-major P × P planes.
The program reads the shift divisor directly from 242. There is no input
for the modulus, computed offsets, padding mask, or any scratch word.
-/

namespace CVPRelease.HashBlock

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Edge (ExactRun)

/-- The caller's entire permitted write region. The actual write set
`writes dst P` is smaller, including in the low register bank. -/
def allowance (dst P : ℕ) : Finset ℕ :=
  rg 20 80 ∪ rg 200 4 ∪ rg 205 5 ∪ {256} ∪ rg dst (1+3*P^2)

theorem writes_allowed (dst P : ℕ) : writes dst P ⊆ allowance dst P := by
  intro i hi
  rw [mem_writes, mem_scratch] at hi
  simp only [allowance, Finset.mem_union, Finset.mem_singleton, mem_rg, pow_two]
  omega

variable {N P B base dst D r l target : ℕ} {rhs : ℤ} {x : Block N}
  {m : Memory} {W : Window}

/-- Full generation in a caller-selected window. All magnitude bounds
are on incoming words. The body and setup establish every temporary,
including the loop counter and the power used as the hash modulus. -/
theorem runs (hN : 0 < N) (hp : 2 ≤ P) (fit : N ≤ P) (hd : 0 < D)
    (enc : BlockABI.Encoded m base x) (req : BlockABI.Request m N P base dst D r l target rhs)
    (src : 256 < base) (out : 256 < dst)
    (srcEnd : base + 3*(N*N) ≤ W.hi) (dstEnd : dst + (1+3*(P*P)) ≤ W.hi)
    (sep : Disjoint (rg base (3*(N*N))) (rg dst (1+3*(P*P))))
    (p : P < 2^B) (d : D < 2^B) (mul : r < 2^B) (sh : 2^l < 2^B)
    (t : target < 2^B) (s : rhs.natAbs < 2^B) (data : Fits x B) (hw : 11*B+1 ≤ W.width) :
    Runs W program m (23+46*P^2) (writes dst P) (fun u =>
      BlockABI.Fields u dst (input hN x P D r l target rhs) ∧
      BlockABI.Encoded u base x ∧ BlockABI.Request u N P base dst D r l target rhs ∧
      u 204 = m 204 ∧ (∀ i : ℕ, 210 ≤ i → i ≤ 255 → u i = m i) ∧
      ∀ i : ℕ, 256 < i → i ∉ rg dst (1+3*(P*P)) → u i = m i) := by
  have lay : Layout W N P base dst := ⟨src, out, srcEnd, dstEnd, sep⟩
  have h := Widths.of_lt fit p d mul sh t s data
  rw [← ticks_eq]
  exact (program_runs hN hp fit hd enc req lay h hw).result fun _ fr done =>
    ⟨done.fields, done.encoded, done.request, preserved fr out⟩

/-- The declared ABI allowance also bounds every intermediate write,
with the exact instruction count, independently of the host placement. -/
theorem prefix_allowed (hN : 0 < N) (hp : 2 ≤ P) (fit : N ≤ P) (hd : 0 < D)
    (enc : BlockABI.Encoded m base x) (req : BlockABI.Request m N P base dst D r l target rhs)
    (lay : Layout W N P base dst) (h : Widths x P D r l target rhs B)
    (hw : width B ≤ W.width) :
    PrefixIn program m (23+46*P^2) (allowance dst P) := by
  rw [← ticks_eq]
  exact prefixIn_mono (program_prefix hN hp fit hd enc req lay h hw).1 (writes_allowed ..)

end CVPRelease.HashBlock

#print axioms CVPRelease.HashBlock.setup
#print axioms CVPRelease.HashBlock.indices
#print axioms CVPRelease.HashBlock.cell
#print axioms CVPRelease.HashBlock.body
#print axioms CVPRelease.HashBlock.program
#print axioms CVPRelease.HashBlock.code
#print axioms CVPRelease.HashBlock.program_clean
#print axioms CVPRelease.HashBlock.program_size
#print axioms CVPRelease.HashBlock.code_length
#print axioms CVPRelease.HashBlock.program_exact
#print axioms CVPRelease.HashBlock.runs
#print axioms CVPRelease.HashBlock.fields_runs
#print axioms CVPRelease.HashBlock.program_prefix
#print axioms CVPRelease.HashBlock.prefix_allowed
#print axioms CVPRelease.HashBlock.program_placed
#print axioms CVPRelease.HashBlock.charged_placed
#print axioms CVPRelease.HashBlock.program_stream_runs
#print axioms CVPRelease.HashBlock.Boundary.singleton_placed
#print axioms CVPRelease.HashBlock.Boundary.asymmetric_runs
#print axioms CVPRelease.HashBlock.Boundary.dirty_handoff
#print axioms CVPRelease.HashBlock.Boundary.zero_multiplier
