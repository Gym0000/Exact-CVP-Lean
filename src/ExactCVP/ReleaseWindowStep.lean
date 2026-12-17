import ExactCVP.ReleasePickLoop
import ExactCVP.ReleaseAdjCheck
import ExactCVP.ReleaseGramRebase
import ExactCVP.ReleaseWindowStepGeometry
import ExactCVP.ReleaseWindowStepBranches

/-!
# A physical projection step on the resident integral Gram cache

The fixed 154-instruction fragment starts with 15 instructions of address
and scale preparation. The unchanged 110 instructions of PickLoop begin
at offset 15. At offset 125 the winning lower cut controls a final branch.

The five input words are n in 205, the cache base in 210, the offset in
211 and a signed fraction in 212–213. The cache starts at or above 257.
The program reads its scale D from the final cache cell. For a positive
quotient x/y, the signed multiplications give xy/y² before absorbing D².
The search receives (xyD², y²). All original arguments and the cache
survive every prefix. The scratch and output cells may be dirty.

The result occupies 50–54 in the order index, lower cut, upper cut, gap,
winning power. Cell 55 is one exactly at a full lower cut. In this case
the pair in 56–57 is untouched. Otherwise these words represent the next
positive variance on the original scale. The pivot is at h plus the lower
cut, and the budget for both the search and the successor remains n.

* `search_runs` and `search_placed` expose the shorter search alone.
* `exact_run` allows a larger compositional window. `runs` uses the
  intrinsic one. `placed` works simultaneously for all host programs.
* `release` starts from the five caller words and the materialization.
  Its `Placed` witness includes the physical subroutine trace, checked
  operand and write sizes, the instruction price sum, and the time bound.
* `Output.projector` and `Output.geometry` identify the mathematical
  projection and the progress guarantee of the physical successor.
-/

namespace CVPRelease.WindowStep

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction power)

variable {m n h a : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {P : Program} {entry : State} {xs : Fin (n-h) → ℚ}

/-- The stop flag and both positive fields of the successor are certified
on the same memory that holds the winning record. -/
theorem Output.words (out : Output a h C p xs s u v) :
    let i := Pick.choose xs s n
    let k := (Pick.lowerCut xs s n i).val
    WordsAt v 50 [↑i, ↑k, ↑(Pick.upperCut xs s n i).val, ↑(Pick.gap xs s n i),
      ↑(power n i)] ∧
    (v 55 = 1 ↔ k = n-h) ∧
    (k = n-h → v 56 = u 56 ∧ v 57 = u 57) ∧
    ∀ ht : k < n-h, v 55 = 0 ∧ 0 < v 56 ∧ 0 < v 57 ∧
      (v 56 : ℚ) / v 57 = Pick.nextVariance s (xs ⟨k, ht⟩) n i ∧
      Pick.afterCut xs s n i k = some ((v 56 : ℚ) / v 57) := by
  intro i k
  refine ⟨out.chosen.answer.words.1, ?_, out.skipped, fun ht => ?_⟩
  · rw [← out.result.none, Pick.afterCut_none_iff]
    exact ⟨fun ge => le_antisymm (cut_le xs s n) ge, fun eq => eq.ge⟩
  · obtain ⟨next, _, pn, pd, eq⟩ := out.result.some ht
    exact ⟨by rw [out.result.stop, ite_eq_left (show cut xs s n < n-h from ht)],
      pn, pd, eq, next.trans (congrArg some eq.symm)⟩

/-- Caller interface at any live PC. No bound or initialized content of
any writable cell is required. The code limit here is just the return PC. -/
theorem release (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (hh : h ≤ n) (high : 257 ≤ a)
    (rank : entry.mem 205 = (n : ℤ)) (base : entry.mem 210 = (a : ℤ))
    (offset : entry.mem 211 = (h : ℤ))
    (resident : Materialized a (cache D X y) entry.mem)
    (hs : 0 < s) (val : (entry.mem 212 : ℚ) / entry.mem 213 = s)
    (live : entry.halted = false) (here : At P entry.pc (program entry.pc)) :
    let p : Fraction := ⟨entry.mem 212, entry.mem 213⟩
    let C := cache D X y
    let xs := Pick.suffixData (gsLengthSq A) h
    let i := Pick.choose xs s n
    let k := (Pick.lowerCut xs s n i).val
    let L := entry.pc+154
    Runs (window a h C p) text entry.mem (ticks n h) writes (Output a h C p xs s entry.mem) ∧
    PrefixIn text entry.mem (fuel xs s n) writes ∧
    ∃ z, Placed a h C p xs s P entry z L ∧
      run P (fuel xs s n) entry = PMF.pure z ∧ z.pc = L ∧ z.halted = false ∧
      SameOutside writes entry.mem z.mem ∧ Materialized a C z.mem ∧
      WordsAt z.mem 50 [↑i, ↑k, ↑(Pick.upperCut xs s n i).val, ↑(Pick.gap xs s n i),
        ↑(power n i)] ∧
      (z.mem 55 = 1 ↔ k = n-h) ∧ decoded z.mem = Pick.afterCut xs s n i k ∧
      (∀ ht : k < n-h, z.mem 55 = 0 ∧ 0 < z.mem 56 ∧ 0 < z.mem 57 ∧
        (z.mem 56 : ℚ) / z.mem 57 = Pick.nextVariance s (xs ⟨k,ht⟩) n i) ∧
      z.time ≤ entry.time + fee a n h L (inputBits C p) := by
  intro p C xs i k L
  have x : Input a h C p entry.mem := ⟨rank,base,offset,rfl,rfl,resident⟩
  obtain ⟨z, out, go⟩ := placed rep full hn high hh hs val x live
  have paid := go P here L le_rfl
  obtain ⟨path, pre, frame, det, pc, awake⟩ := paid.returned
  obtain ⟨record, flag, _, next⟩ := out.words
  refine ⟨path,pre,z,paid,det,pc,awake,frame,out.chosen.input.resident,
    record,flag,out.result.decode,fun ht => ?_,paid.cost⟩
  obtain ⟨bit,pn,pd,eq,_⟩ := next ht
  exact ⟨bit,pn,pd,eq⟩

#print axioms setup
#print axioms PickLoop.program
#print axioms searchProgram
#print axioms handoff
#print axioms text
#print axioms program
#print axioms host
#print axioms positivePair
#print axioms successor
#print axioms fuel
#print axioms ticks
#print axioms image
#print axioms program_length
#print axioms invariant
#print axioms search_placed
#print axioms successor_spec
#print axioms tail_accesses
#print axioms exact_run
#print axioms runs
#print axioms metered
#print axioms placed
#print axioms Output.projector
#print axioms Output.geometry
#print axioms Output.words
#print axioms release
#print axioms zero_offset
#print axioms tie_run
#print axioms empty_run
#print axioms max_branches
#print axioms nonempty_full

end CVPRelease.WindowStep
