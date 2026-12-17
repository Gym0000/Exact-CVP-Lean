import ExactCVP.ReleaseNextNormSpine

/-!
# Optional caller-side handoff on an open edge

This separate three-instruction fragment illustrates use of the result.
The main entry always preserves the five arguments. Only a caller that
has elected to continue changes the offset and the two variance words.
No memory clear, new cache, new scalar budget, or recursive loop is needed.
-/

namespace CVPRelease.NextNorm

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction pivots)
open WindowStep (cut Input Room window allowance)
open WarmTargets (PairAt)
open ExpLoop (Exact)
open FasterSVP.GDD26.Lib.Binary (gcdIterations gcdIterations_le_size)

open Spine (Frame)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open CacheRAM (targets diagonals predecessors denominator)
open WindowStep (inputBits)

variable {m n h a H L : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window} {xs : Fin (n-h) → ℚ} {entry z : State} {P : Program}

variable {b : ℕ} {sq : Fin n → ℚ} {f g : Frame n} {initial : ℚ}

/-- Add the local cut to the current offset. The proper flag is zero. -/
def reloadOps : Ops :=
  [.add r[211] r[211] r[51], .add r[212] r[56] r[55], .add r[213] r[57] r[55]]

def reload : Text := block reloadOps
def reloadProgram (pc : ℕ) : Program := fragment ctl (lowered reload) pc
def reloadWrites : Finset ℕ := {211,212,213}
def reloadWindow (n b : ℕ) : Window := ⟨258, 258, payloadBits n b, by decide⟩

theorem reload_length (pc : ℕ) : (reloadProgram pc).length = 3 :=
  LinftySVP.Algorithm.Structured.fragment_length ..

private theorem reloaded {w : Memory} (high : 257 ≤ a) (x : Input a f.start C p v)
    (fr : SameOutside reloadWrites v w) (offset : w 211 = (g.start : ℤ))
    (num : w 212 = g.variance.num) (den : w 213 = (g.variance.den : ℤ)) :
    Input a g.start C (pack g.variance) w := by
  have keep (i : ℕ) (hi : a ≤ i) : w i = v i := fr i (by
    simp only [reloadWrites, Finset.mem_insert, Finset.mem_singleton]
    omega)
  refine ⟨(fr _ (by decide)).trans x.rank, (fr _ (by decide)).trans x.base, offset, num, den,
    ⟨fun i j => (keep _ ?_).trans (x.resident.entries i j),
      fun i => (keep _ ?_).trans (x.resident.target i),
      fun i => (keep _ ?_).trans (x.resident.diag i),
      fun i => (keep _ ?_).trans (x.resident.prev i),
      (keep _ ?_).trans x.resident.den, x.resident.positive⟩⟩
  all_goals try simp only [denominator, predecessors, diagonals, targets]
  all_goals omega

/-- This exact path is available in any sufficiently wide caller window.
Every source fits, including the two inputs of the offset addition. -/
theorem reload_exact (hn : 0 < n) (high : 257 ≤ a)
    (room : 256 < W.hi) (wide : payloadBits n b ≤ (W.env 0).width)
    (out : Output a f.start C p (f.data sq) f.variance u v)
    (pass : Handoff sq initial C b f u v) (next : NextEntry C b f g v) :
    Exact W reload v 3 reloadWrites (Input a g.start C (pack g.variance)) := by
  have size := ((record_sizes hn (f.data sq) f.variance).2.2.2.2.2.trans
    (payload_growth hn b)).trans wide
  have wh : bits (v 211) ≤ (W.env 0).width := by
    rw [out.input.offset]
    exact (Nat.size_le_size pass.ctx.bounded).trans size
  have wc := (out.record_bits hn 51 (by decide) (by decide)).trans
    ((payload_growth hn b).trans wide)
  have num := next.fields.1.trans wide
  have den := next.fields.2.trans wide
  have safe : safeBlock W reloadOps v := by
    simp [reloadOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, wh, wc, next.flag, num, den]
    omega
  have wr : writesIn reloadWrites reloadOps v := by
    simp [reloadOps, writesIn, Named.Op.lower, writeAddress, reloadWrites]
  have pairDen : v 57 = (g.variance.den : ℤ) := next.pair.den
  apply Exact.of_block reloadOps safe wr
  refine reloaded high out.input (evalBlock_frame wr) ?_ ?_ ?_
  all_goals simp [reloadOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    next.flag, next.offset, next.pair.num, pairDen]

/-- A paid copy at any placement produces a new *physical* input with the
same entry bound. Its successor invocation needs no workspace assumption. -/
theorem reload_placed (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (hn : 0 < n) (high : 257 ≤ a)
    (out : Output a f.start (cache D X y) p (f.data (gsLengthSq A)) f.variance u entry.mem)
    (pass : Handoff (gsLengthSq A) initial (cache D X y) b f u entry.mem)
    (next : NextEntry (cache D X y) b f g entry.mem)
    (live : entry.halted = false) :
    let C := cache D X y
    let p' := pack g.variance
    ∃ z, Input a g.start C p' z.mem ∧ inputBits C p' ≤ entryBits C b ∧
      Runs (window a g.start C p') text z.mem (ticks C g.start p') writes
        (Output a g.start C p' (g.data (gsLengthSq A)) g.variance z.mem) ∧
      ∀ P, At P entry.pc (reloadProgram entry.pc) → ∀ L, entry.pc+3 ≤ L →
        PickScan.Execution (reloadWindow n b) reload reloadWrites P entry z 3 3 L := by
  intro C p'
  have path := reload_exact hn high (W := reloadWindow n b) (by change 256 < 258; decide)
    (WarmTargets.env_width (reloadWindow n b)) out pass next
  have small : (lowered reload).size ≤ (reloadWindow n b).hi := by change 3 ≤ 258; decide
  have regs : ∀ i ∈ reloadWrites, i ≤ 256 := by
    simp only [reloadWrites, Finset.mem_insert, Finset.mem_singleton]
    omega
  obtain ⟨z, _, input, go⟩ := PickScan.placed rfl small regs path.runs live
  obtain ⟨_, steps, _⟩ := path
  have pos : g.start ≤ n := next.edge.start ▸ f.finish_le pass.ctx.bounded
  refine ⟨z, input, ?_, runs rep full hn high pos next.positive (fraction_value _) input,
    fun P here L lim => ?_⟩
  · rw [show p' = readPair entry.mem from next.canonical.symm]
    exact next.input
  · have h := go P here L lim
    rwa [Attempt.steps_unique h.path steps] at h

#print axioms reloadOps
#print axioms reload
#print axioms reloadProgram
#print axioms reload_length
#print axioms reload_exact
#print axioms reload_placed

end CVPRelease.NextNorm
