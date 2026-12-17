import ExactCVP.ReleaseFlexBucketResult
import ExactCVP.ReleaseFlexBucketBudget

/-!
# Resident and placed execution in the caller

The proof takes the witness of the library run before applying the step
bound. The write prefix stops at the actual return, including when the
quota comparison skips the whole emission loop.
-/

namespace CVPRelease.FlexBucket

open CVP.Recombination (Draw)
open Spec (Coeff)
open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives (coinFree)
open Pilot

/-- Exactly the relocated pilot fragment. There is no setup or halt instruction. -/
def program (pc : ℕ) : Program := fragment ctl (lowered R.workText) pc

theorem clean : coinFree (lowered R.workText) = true := R.work_clean

theorem program_length (pc : ℕ) : (program pc).length = 258 := by
  rw [program, LinftySVP.Algorithm.Structured.fragment_length]
  exact Batch.work_size

variable {n k : ℕ} {φ : Draw k n} {xs : List (Coeff n)} {p Q : ℕ}
  {m : Memory} {t v : State} {P : Program}

/-- Expanded calling convention, with no requirements on the rest of memory. -/
theorem loaded_iff : (request p Q φ xs).Loaded m ↔
    let u := xs.length
    let ep := p+k*n
    let xp := ep+k
    let l := xp+u*n
    let r := l+u
    let h := r+u
    let j := h+2^k+2^k+u
    let out := j+2^k+2^k+u+1
    B.desc m u n k Q ep p xp l r h j out ∧
    B.Tagged m p (B.flat (fun i j => decide ((φ.1 i j).val = 1))) ∧
    B.Tagged m ep (List.ofFn (fun i => decide ((φ.2 i).val = 1))) ∧
    B.Tagged m xp (B.flat (fun i => BucketOrder.parity (xs.get i))) := Iff.rfl

/-- Raw signed rows, already represented by their tagged residues. -/
theorem resident (hu : 0 < xs.length) (hk : k = Nat.log 2 xs.length) (hp : 258 ≤ p)
    (d : (request p Q φ xs).Loaded m) :
    Runs (request p Q φ xs).win R.workText m
      (R.coreSteps xs.length n k (emitted Q φ xs)) (request p Q φ xs).Writes
      (Result p Q φ xs) := by
  rw [← emitted_eq p]
  exact ((request p Q φ xs).resident ⟨hu,hk⟩ hp d).result fun _ _ a => result_of_answer a

/-- Data preserved at every prefix, with the exclusive upper limit expressed
in terms of the actual number of emitted pairs. -/
structure Preserved (p Q : ℕ) (φ : Draw k n) (xs : List (Coeff n)) (m z : Memory) : Prop where
  frame : SameOutside (request p Q φ xs).Writes m z
  loaded : (request p Q φ xs).Loaded z
  high : ∀ a, 256 < a →
    (a < (request p Q φ xs).l ∨ a = (request p Q φ xs).out-1 ∨
      (request p Q φ xs).out+2*emitted Q φ xs ≤ a) → z a = m a

theorem preserved {z : Memory} (hp : 258 ≤ p) (d : (request p Q φ xs).Loaded m)
    (fr : SameOutside (request p Q φ xs).Writes m z) : Preserved p Q φ xs m z := by
  refine ⟨fr, Batch.loaded_keep _ hp d fr, ?_⟩
  rw [← emitted_eq p]
  exact Batch.high_frame _ fr

/-- A bounded deterministic return to pc+258, with the real cost and the
same prefix and final frame in every placement. -/
structure Paid (p Q : ℕ) (φ : Draw k n) (xs : List (Coeff n)) (P : Program)
    (t v : State) (steps : ℕ) : Prop where
  bound : steps ≤ R.coreSteps xs.length n k (emitted Q φ xs)
  prefixIn : PrefixIn R.workText t.mem steps (request p Q φ xs).Writes
  returned : LabelMaterial.Returned (request p Q φ xs).win (t.pc+258) P t v 258
    steps (request p Q φ xs).Writes
  result : Result p Q φ xs v.mem
  time : v.time ≤ t.time + bitCost xs.length n p Q t.pc (emitted Q φ xs)
  final : Preserved p Q φ xs t.mem v.mem
  pre : ∀ i ≤ steps, ∀ y ∈ (run P i t).support, Preserved p Q φ xs t.mem y.mem

/-- No bound on the surrounding program, the caller's clock or the prior
contents of scratch, control, tables and output is required. -/
theorem paid (hu : 0 < xs.length) (hk : k = Nat.log 2 xs.length) (hp : 258 ≤ p)
    (d : (request p Q φ xs).Loaded t.mem) (live : t.halted = false)
    (code : At P t.pc (program t.pc)) :
    ∃ steps v, Paid p Q φ xs P t v steps := by
  obtain ⟨z,b,path,hb,res,fr,pre⟩ := resident hu hk hp d
  have exactRun : Edge.ExactRun (request p Q φ xs).win R.workText t.mem z b
      (request p Q φ xs).Writes := ⟨path,fr,pre⟩
  obtain ⟨y,ret,out⟩ := LabelMaterial.placed (L := t.pc+258) (post := Result p Q φ xs)
    exactRun res live code (by rw [Batch.work_size])
  rw [Batch.work_size] at ret
  have final := ret.frame b le_rfl y (by rw [ret.result]; exact (PMF.mem_support_pure_iff _ _).mpr rfl)
  refine ⟨b,y,hb,pre,ret,out,?_,preserved hp d final,
    fun i hi s hs => preserved hp d (ret.frame i hi s hs)⟩
  have cost := (request p Q φ xs).charge ⟨hu,hk⟩ t.pc
  rw [emitted_eq] at cost
  exact ret.time.trans (Nat.add_le_add_left ((Nat.mul_le_mul_left _ hb).trans cost) _)

#print axioms R.workText
#print axioms program
#print axioms clean
#print axioms program_length
#print axioms loaded_iff
#print axioms resident
#print axioms preserved
#print axioms paid

end CVPRelease.FlexBucket
