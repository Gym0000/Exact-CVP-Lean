import ExactCVP.ReleaseGroupLoadCode

/-! # Bounded straight-line allocation and installation of all ports -/

namespace CVPRelease.GroupLoad

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable)
open Split (IntTable)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Spec (Coeff)
open Twice (Pair Cleared keepRows selectPairs)
open TileRows (chosen)
open DualDedup (Before sliceIDs sourceWidth pipelineWindow pipelineWrites pipelineTicks finish advance)
open DedupPayload (dataWidth)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
variable {W : Window} {b : Bases} {r g m n u j k i a : ℕ} {s v z : Memory}
  {raw : List (Pair n)} {p : Pairs raw.length u} {A : IntTable u n}
  {C : Cleared m n} {h d : Coeff n} {P : Program} {t q : State}

theorem load_safe (l : Space b r g m) (hj : j < g) (pos : 0 < r)
    (room : b.work r m ≤ W.hi) (a : Bank b r m j s) : safeBlock W loadOps s := by
  have := l.high
  have := l.mid.bound
  have := l.delta.bound
  have := l.sorted.bound
  have := l.pairs.bound
  have := l.desc.bound
  have := Nat.le_mul_of_pos_left m pos
  unfold Bases.work at room
  simp [loadOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
    memoryAddresses, Finsupp.update_apply, a.dim, a.count, a.sorted, a.desc, a.pairs,
    a.mid, a.delta, a.index, a.free]
  simp only [← Nat.cast_mul, ← Nat.cast_add]
  repeat' apply And.intro
  all_goals first | apply address_word; omega | omega

theorem load_writes (s : Memory) : writesIn loadRegs loadOps s := by
  simp [loadOps, writesIn, Named.Op.lower, writeAddress, loadRegs]

/-- This is the actual memory immediately before the 764-instruction text.
The bound on the dimension follows from one nonempty raw array. -/
theorem load_exact (l : Space b r g m) (hj : j < g) (pos : 0 < r)
    (room : b.work r m ≤ W.hi) (a : Bank b r m j s) :
    ∃ v, ExactRun W (block loadOps) s v 15 loadRegs ∧
      GroupSlice.Args (b.slice r m) r m j v ∧ v 234 = (b.work r m : ℤ) := by
  refine ⟨_, ExactRun.ofBlock _ (load_safe l hj pos room a) (load_writes s), ?_, ?_⟩
  · constructor <;>
      simp [loadOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, Bases.slice,
        a.dim, a.count, a.sorted, a.desc, a.pairs, a.mid, a.delta, a.index, a.free]
  · simp [loadOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, Bases.work,
      a.free, a.count, a.dim, mul_two, add_assoc]

#print axioms load_safe
#print axioms load_exact

end CVPRelease.GroupLoad
