import ExactCVP.ReleaseGramActual
import ExactCVP.ReleaseShearRAM
import ExactCVP.ReleaseCacheRAMSplit
import ExactCVP.ReleaseCacheRAMWire
import ExactCVP.ReleaseCacheRAMShear
import ExactCVP.ReleaseCacheRAMTests
import ExactCVP.ReleaseCacheRAMChecks

/-!
# Physical construction of the reusable Gram cache

All images are deterministic, fixed LinftySVP texts. The entry PC is arbitrary.
The four Gram descriptors in 210, 211, 212 and 216 are m, p, q and n. Register
230 holds the cache base a and register 231 holds the original positive D.

* `text` takes two packed tables, with the original columns and target at q
  and the completed Gram table at p. Its 69 instructions make n(n+1) calls
  to `GramRAM.dotText`. See `cache_release` for a charged execution and
  `accesses` for the exact loads and stores at every tick.
* `fullText` starts with only the table at q. Five instructions save the
  descriptors, 85 run `GramRAM.fullText`, four restore the descriptors and
  69 construct the cache. See `materialize` for the physical intermediate
  state and the contiguous output. See `prepare_release` for rational inputs.
* `linkedText` also reads k, the resident T base and the next destination
  from 232, 233 and 234. It installs the six shear registers in eight more
  instructions. `linked_placed` returns both `CacheAt` and `BatchInput`.
  `batch_placed` continues into the existing 131-instruction shear consumer.

The buffer above 257 contains n² entries by rows, n products with the
original target, n diagonals, n predecessors and D. The diagonal from
row i is the scale for cut i+1. The predecessor for row zero is one.
Register 38 also holds the last scale, including when n is zero. The
width proof uses the determinant bound simultaneously at all cuts.
-/

namespace CVPRelease.CacheRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column Table dot basis)
open GramRAM (Packed Small DotInput DotLayout GramLayout dotText dotTicks dotWrites
  dotWidth dot_bits dot_fits dot_exact mem_dotWrites Placed code)
open Edge (ExactRun RowAt Fits)

variable {W : Window} {s u : Memory} {p q a m n w k : ℕ} {D : ℤ}
  {X : Data m n} {y : Column m} {S : Table m n}

open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
variable {z : State} {P : Program}

/-- A magnitude bound for every physical output slot, including D. -/
theorem Built.region (h : Built p q a D X y (GramCore.run X y n) u)
    (ind : LinearIndependent ℚ (basis X).col) (small : Small w X y) (den : bits D ≤ w) :
    Edge.RegionFits u a (cells n) (GramActual.field m n w) := by
  obtain ⟨entries,tgt,diag,cut,_⟩ := h.bounds ind small
  intro j hj
  rw [GramActual.field_eq]
  have le : GramInteger.storeBits m n w ≤ w+GramInteger.storeBits m n w := Nat.le_add_left ..
  unfold cells at hj
  by_cases mat : j < n*n
  · let i : Fin (n*n) := ⟨j,mat⟩
    have b := entries i.divNat i.modNat
    rw [Nat.add_assoc,Edge.flat_index] at b
    exact b.trans le
  by_cases t : j < n*n+n
  · let i : Fin n := ⟨j-n*n,by omega⟩
    rw [show a+j = targets a n+i.val by unfold targets; dsimp [i]; omega]
    exact (tgt i).trans le
  by_cases e : j < n*n+n+n
  · let i : Fin n := ⟨j-(n*n+n),by omega⟩
    rw [show a+j = diagonals a n+i.val by unfold diagonals targets; dsimp [i]; omega]
    exact (diag i).trans le
  by_cases d : j < n*n+3*n
  · let i : Fin n := ⟨j-(n*n+2*n),by omega⟩
    have b := cut i.val i.isLt.le
    rw [cutAddress,ite_eq_left i.isLt] at b
    rw [show a+j = predecessors a n+i.val by
      unfold predecessors diagonals targets
      dsimp [i]
      omega]
    exact b.trans le
  rw [show a+j = denominator a n by unfold denominator predecessors diagonals targets; omega,
    h.cache.den]
  exact den.trans (Nat.le_add_right ..)

/-- Main one-input theorem. The same execution witnesses the library judgment,
the intermediate state, the caller's write prefix and the time bound.
The full record in the conclusion supplies the two preserved tables,
the diagonal and predecessor identities and equality of both final scales. -/
theorem materialize (lay : Buffers p q a m n)
    (sep : Disjoint (rg q ((n+1)*m)) (rg p ((n+1)*m)))
    (input : Initial p q a D X y z.mem) (ind : LinearIndependent ℚ (basis X).col)
    (small : Small w X y) (pos : 0 < D) (den : bits D ≤ w)
    (live : z.halted = false) (here : At P z.pc (fullProgram z.pc)) :
    let S := GramCore.run X y n
    let W := window p q a m n w
    let A := addressBudget p q a m n z.pc
    let E := fullWrites p a m n
    Runs W fullText z.mem (fullTicks m n) E (Complete p q a D X y) ∧
    PrefixIn fullText z.mem (fullTicks m n) E ∧
    ∃ r v, Charged W P z r prepareText 94 (prepareTicks m n) (prepareWrites p m n)
        (fun u => Input p q a D X y S u ∧ u 214 = S.denom) ∧
      Chunks.Follows P r (accessLog p q a D X y S) ∧
      Charged W P z v fullText 163 (fullTicks m n) E (Complete p q a D X y) ∧
      SameOutside E z.mem v.mem ∧ Stores P z (fullTicks m n) a n v.mem ∧
      WordsAt v.mem a (words (LevelReuse.extract D X y S)) ∧
      Edge.RegionFits v.mem a (cells n) (GramActual.field m n w) ∧
      (∀ l (hl : l ≤ n), v.mem (cutAddress a n l) = GramInteger.scale X S l hl ∧
        v.mem (cutAddress a n l) = (GramCore.run X y l).denom) ∧
      PrefixBounds P z (fullTicks m n) W.hi (operandBudget m n w A) ∧
      v.time ≤ z.time + priceBudget m n w A * fullTicks m n := by
  obtain ⟨r,v,first,_,trace,done,stores⟩ := full_split (lay.layout w) sep input ind small pos
    (denominator_fits _ _ _ _ _ den) le_rfl live here
  have built := done.result.toBuilt
  exact ⟨done.runs,done.prefixIn,r,v,first,trace,done,done.frame,stores,built.cache.flat,
    built.region ind small den,fun _ hl => built.cut hl,done.polynomial (by decide)⟩

#print axioms text
#print axioms program
#print axioms fullText
#print axioms fullProgram
#print axioms toBatchText
#print axioms linkedText
#print axioms linkedProgram
#print axioms batchText
#print axioms batchProgram
#print axioms Built.region
#print axioms materialize
#print axioms cache_release
#print axioms full_split
#print axioms prepare_release
#print axioms linked_placed
#print axioms batch_placed
#print axioms zero_columns
#print axioms zero_rows
#print axioms full_zero_rows
#print axioms all_empty
#print axioms signed_handoff
end CVPRelease.CacheRAM
