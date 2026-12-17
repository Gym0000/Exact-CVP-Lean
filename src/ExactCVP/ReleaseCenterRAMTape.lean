import ExactCVP.ReleaseCenterRAMCallPlaced

/-!
# The actual prefix of a reserved chunk

The caller points 225 to the beginning of the selected chunk. The
center uses no tags. The sampler consumes exactly the slots charged by
IntegerReverse and does not need an interface for synthetic padding.
-/

namespace CVPRelease.CenterRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open CVPBase.Distance (clear)

open SamplingABI (tapeSize blockSize tape_eq)
open ScalarBounds (ratBits)

open ScalarBounds (tapeBound)
open IntegerReverse (needed takeBits tapeBits)

variable {q c : ℚ} {m : Memory} {p w src b d : ℕ}

theorem tapeSize_eq (hq : 0 < q) (c : ℚ) (p : ℕ) :
    tapeSize q c p = needed p q c := by
  rw [tape_eq hq, Reverse.needed, Reverse.delta_eq]

theorem blockSize_eq (hq : 0 < q) (c : ℚ) (p : ℕ) :
    blockSize q c p = ScalarBounds.indexBits q c p + ScalarBounds.coinBits p := by
  rw [blockSize, Setup.index_eq, ScalarBounds.indexBits, ScalarBounds.bits_eq_size,
    SamplingABI.count_eq hq, ScalarBounds.count_eq hq, ScalarBounds.scalarBudgetT_eq]
  rfl

theorem reindex_take (hq : 0 < q) (c : ℚ) (p : ℕ) (x : Scalar.Tape b) :
    Scalar.reindex (tape_eq hq c p) (takeBits (tapeSize q c p) x) =
      takeBits (Scalar.tapeBits (.shifted c) q (1 / 2 ^ p)) x := by
  funext j
  rfl

theorem Sample.reverse {src w : ℕ} {hq : 0 < q} {x : Scalar.Tape b}
    (s : Sample hq src w (takeBits (tapeSize q c p) x) m) :
    m 244 = IntegerReverse.draw p q c x ∧
    m 246 = (IntegerReverse.trials p q c x : ℤ) ∧
    m 225 = ((src + IntegerReverse.usedBits p q c x : ℕ) : ℤ) := by
  have eq : IntegerReverse.run p q c x = (ScalarLoop.used m, m 244) := by
    let read := fun δ => (IntegerSampler.plan q c δ).run
      (takeBits (Scalar.tapeBits (.shifted c) q δ) x)
    exact (congrArg read (Reverse.delta_eq p)).trans
      ((congrArg (IntegerSampler.plan q c (1 / 2 ^ p)).run (reindex_take hq c p x).symm).trans
        s.result.plan)
  rw [IntegerReverse.run_pair, Prod.mk.injEq] at eq
  refine ⟨eq.2.symm, ?_, ?_⟩
  · rw [s.result.counter, eq.1]
  · rw [s.result.cursor, IntegerReverse.usedBits, eq.1, blockSize_eq hq]

theorem take_tags {x : Scalar.Tape b} (tags : Pilot.B.Tagged m src (List.ofFn x))
    {k : ℕ} (fits : k ≤ b) :
    Pilot.B.Tagged m src (List.ofFn (takeBits k x)) := by
  apply Draw.tagged_ofFn_iff.mpr
  intro i
  rw [Reverse.takeBits_apply fits]
  exact Draw.tagged_ofFn_iff.mp tags (i.castLE fits)

/-- The base of chunk i on the flat tagged tape. -/
def chunkBase (src w p : ℕ) (i : Fin d) := src + i.val * tapeBound w p

theorem chunk_args {W : Window} {B : ℕ} {x : Scalar.Tape (tapeBits d w p)}
    (i : Fin d) (hq : 0 < q) (hp : 1 ≤ p) (hw : ratBits q ≤ w) (hb : ratBits q ≤ B)
    (ctrl : Controls m q p (chunkBase src w p i)) (high : 257 < src)
    (tags : Pilot.B.Tagged m src (List.ofFn x)) (room : src + tapeBits d w p ≤ W.hi)
    (wide : ScalarLoop.width (B+p) ≤ W.width) :
    CallArgs W m q c p (chunkBase src w p i) B
      (takeBits (tapeSize q c p) (Scalar.chunk (w := tapeBound w p) x i)) := by
  have fit := (tapeSize_eq hq c p).trans_le (Reverse.needed_le hq hw hp c)
  have endChunk := Nat.mul_le_mul_right (tapeBound w p) i.isLt
  rw [Nat.succ_mul] at endChunk
  unfold Reverse.tapeBits at room
  refine ⟨ctrl, hq, hp, hb, ?_, take_tags (Roll.tagged_chunk tags i) fit, ?_, wide⟩
  all_goals unfold chunkBase; omega

#print axioms chunkBase
#print axioms Sample.reverse
#print axioms chunk_args

end CVPRelease.CenterRAM

