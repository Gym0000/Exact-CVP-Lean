import ExactCVP.ReleaseNextNormCode

/-!
# Specializing the library path to two strictly positive words

The general normalization theorem offers the whole library scratch bank.
Here the orientation takes its one-step exit, the seed uses the nonnegative
numerator, and the eight instructions of the Euclidean loop have just four
possible destinations. This also identifies the exact number of divisions.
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

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)
open LinftySVP.Implementation.FractionNormalize (canonical_fields canonical_width)
open RSA.RAM.Lib.Build (Trace)

variable {W : Window} {u v : Memory} {x d : ℤ} {k b : ℕ}

private def loopOp : Instr → Bool
  | .emod 37 33 30 | .add 33 30 40 | .add 30 37 40 | .const 256 1 | .jmpPos .. => true
  | _ => false

private theorem loop_write {i : Instr} {r : ℕ} (ok : loopOp i = true)
    (hit : writeTarget u i = some r) : r ∈ Scalar.gcdWrites := by
  unfold loopOp at ok
  split at ok <;> first | contradiction | (simp [writeTarget] at hit; subst r; decide)

/-- The local prefix bound puts every fetched instruction in the placed
loop, even with arbitrary code immediately before or after the loop. -/
theorem gcd_prefix (path : Steps W Scalar.gcdLoop u v k) :
    PrefixIn Scalar.gcdLoop u k Scalar.gcdWrites := by
  intro P s mem live code j hj z hz _ i fetch r hit
  subst u
  have data := PickScan.local_prefix (by rfl) path live code
  obtain ⟨_, lo, hi, _⟩ := data j hj z hz
  have pos : s.pc + (z.pc-s.pc) = z.pc := by omega
  have get := code (z.pc-s.pc) (by
    rw [LinftySVP.Algorithm.Structured.fragment_length]
    omega)
  rw [pos, fetch] at get
  have all : (fragment ctl (lowered Scalar.gcdLoop) s.pc).all loopOp = true := rfl
  exact loop_write (List.all_eq_true.mp all i (List.mem_of_getElem? get.symm)) hit

theorem positive_seed (room : 256 < W.hi) (num : u 20 = x) (den : u 21 = d)
    (px : 0 < x) (pd : 0 < d) (wx : bits x ≤ (W.env 0).width)
    (wd : bits d ≤ (W.env 0).width) :
    ∃ v, Trace W scratch Scalar.gcdSeed u v 7 ∧
      v 33 = (x.natAbs : ℤ) ∧ v 30 = (d.natAbs : ℤ) ∧ v 40 = 0 ∧ v 20 = x ∧ v 21 = d := by
  let a := evalBlock Scalar.gcdSeedOps u
  have seed : Trace W scratch (block Scalar.gcdSeedOps) u a 3 := by
    apply Writer.block_trace
    · simp [Scalar.gcdSeedOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
        memoryAddresses, operands, Finsupp.update_apply, num, den, wx, wd]
      omega
    · simp [Scalar.gcdSeedOps, writesIn, Named.Op.lower, writeAddress, scratch]
  obtain ⟨neg, ad, az, ax, ay⟩ : a 36 = -x ∧ a 30 = d ∧ a 40 = 0 ∧ a 20 = x ∧ a 21 = d := by
    simp [a, Scalar.gcdSeedOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, num, den]
  have set := Build.add_run (m := a) r[33] r[20] r[40] room (E := scratch)
    (by decide) (by change bits (a 20) ≤ _; rwa [ax]) (by change bits (a 40) ≤ _; rw [az]; exact Nat.zero_le _)
  have off : ¬0 < a 36 := by omega
  have test : bits (a 36) ≤ (W.env 0).width := by simpa [neg] using wx
  have arm := (set.seq (Trace.skip W scratch _)).ifNonpos (r := r[36])
    (a := block [.add r[33] r[36] r[40]]) off room test (by decide)
  refine ⟨_, seed.seq arm, ?_⟩
  simp [show ctl = 256 from rfl, Finsupp.update_apply, ax, ay, az, ad,
    Int.natAbs_of_nonneg px.le, Int.natAbs_of_nonneg pd.le]

/-- The positive path of the unmodified scalar text. Register 33 still
contains the real gcd at return. The two exact quotients are the canonical
rational fields, including when the gcd is the whole denominator. -/
theorem core_trace (room : 256 < W.hi) (num : u 20 = x) (den : u 21 = d)
    (px : 0 < x) (pd : 0 < d) (wx : bits x ≤ b) (wd : bits d ≤ b)
    (wide : b ≤ (W.env 0).width) :
    let q := (x : ℚ) / d
    ∃ v, Trace W scratch Scalar.normCore u v (coreFuel x d) ∧
      PairAt v 20 q ∧ WarmTargets.Fits b q ∧ v 33 = (Int.gcd x d : ℤ) := by
  intro q
  have orient : Trace W scratch Scalar.orientText u u 1 := by
    rw [Scalar.orientText_eq]
    apply (Trace.skip W scratch u).ifPos (r := r[21]) _ room
    · change bits (u 21) ≤ _
      rw [den]
      exact wd.trans wide
    · change 0 < u 21
      rwa [den]
  obtain ⟨a, seed, an, ad, az, ax, ay⟩ :=
    positive_seed room num den px pd (wx.trans wide) (wd.trans wide)
  obtain ⟨t, steps, keep, g⟩ := Scalar.gcdLoop_run a x.natAbs d.natAbs an ad az room
    (wx.trans wide) (wd.trans wide)
  have loop := (show Trace W Scalar.gcdWrites Scalar.gcdLoop a t _ from
    ⟨steps, keep, gcd_prefix steps⟩).mono (show Scalar.gcdWrites ⊆ scratch by decide)
  have tx := (keep 20 (by decide)).trans ax
  have td := (keep 21 (by decide)).trans ay
  have tg : t 33 = (Int.gcd x d : ℤ) := g
  have wg : bits (t 33) ≤ (W.env 0).width := by
    rw [tg]
    exact (Nat.size_le_size (Int.gcd_le_natAbs_right x pd.ne')).trans (wd.trans wide)
  have div : Trace W scratch (block Scalar.normDivide) t (evalBlock Scalar.normDivide t) 2 := by
    apply Writer.block_trace
    · simp [Scalar.normDivide, safeBlock, safeOp, Named.Op.lower, instruction, eval,
        memoryAddresses, operands, Finsupp.update_apply, tx, td, wx.trans wide, wd.trans wide, wg]
      omega
    · simp [Scalar.normDivide, writesIn, Named.Op.lower, writeAddress, scratch]
  obtain ⟨hn, hd⟩ := canonical_fields x d pd
  refine ⟨_, orient.seq (seed.seq (loop.seq div)), ⟨?_, ?_⟩, canonical_width x d pd b wx wd, ?_⟩
  all_goals simp [q, Scalar.normDivide, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    tx, td, tg, hn, hd]

#print axioms gcd_prefix
#print axioms positive_seed
#print axioms core_trace

end CVPRelease.NextNorm
