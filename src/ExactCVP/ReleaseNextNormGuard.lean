import ExactCVP.ReleaseNextNormCore

/-! # The two branches at the return of WindowStep -/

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
open RSA.RAM.Lib.Build (Trace)

variable {m n h a H L : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window} {xs : Fin (n-h) → ℚ} {entry z : State} {P : Program}

variable {x d : ℤ} {b : ℕ} {q : ℚ}

theorem take_trace (room : 256 < W.hi) (flag : u 55 = 0)
    (wx : bits (u 56) ≤ (W.env 0).width) (wd : bits (u 57) ≤ (W.env 0).width) :
    ∃ v, Trace W scratch (block takeOps) u v 2 ∧
      v 20 = u 56 ∧ v 21 = u 57 ∧ v 55 = 0 := by
  refine ⟨_, Writer.block_trace takeOps ?_ ?_, ?_⟩
  · simp [takeOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, flag, wx, wd]
    omega
  · simp [takeOps, writesIn, Named.Op.lower, writeAddress, scratch]
  · simp [takeOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, flag]

theorem put_trace (room : 256 < W.hi) (flag : u 55 = 0)
    (arg : PairAt u 20 q) (fit : WarmTargets.Fits (W.env 0).width q) :
    ∃ v, Trace W {56,57} (block putOps) u v 2 ∧ PairAt v 56 q := by
  have den : u 21 = (q.den : ℤ) := arg.den
  refine ⟨_, Writer.block_trace putOps ?_ ?_, ⟨?_, ?_⟩⟩
  · simp [putOps, safeBlock, safeOp, Named.Op.lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, flag, arg.num, den, fit.1, fit.addr]
    omega
  · simp [putOps, writesIn, Named.Op.lower, writeAddress]
  all_goals simp [putOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, flag, arg.num, den]

/-- In particular this statement has no premise on either old output word. -/
theorem stop_trace (room : 256 < W.hi) (stop : u 55 = 1) :
    Trace W ∅ guardPair u u 1 := by
  have on : 0 < u 55 := by omega
  have size : bits (u 55) ≤ (W.env 0).width := by rw [stop]; exact WarmTargets.one_width W
  exact (Trace.skip W ∅ u).ifPos (r := r[55]) (b := reducePair) on room size

/-- The scalar trace between the two copies is retained for host placement. -/
theorem reduce_trace (room : 256 < W.hi) (flag : u 55 = 0)
    (px : 0 < u 56) (pd : 0 < u 57) (wx : bits (u 56) ≤ b) (wd : bits (u 57) ≤ b)
    (wide : b ≤ (W.env 0).width) (val : (u 56 : ℚ) / u 57 = q) :
    ∃ a t z, Trace W scratch (block takeOps) u a 2 ∧ a 20 = u 56 ∧ a 21 = u 57 ∧
      Trace W scratch Scalar.normCore a t (coreFuel (u 56) (u 57)) ∧ PairAt t 20 q ∧
      Trace W {56,57} (block putOps) t z 2 ∧ PairAt z 56 q ∧
      z 33 = (Int.gcd (u 56) (u 57) : ℤ) := by
  obtain ⟨a, copy, an, ad, zero⟩ := take_trace room flag (wx.trans wide) (wd.trans wide)
  obtain ⟨t, path, pair, width, gcd⟩ := core_trace room an ad px pd wx wd wide
  rw [val] at pair width
  have flag' := (path.frame 55 (by decide)).trans zero
  obtain ⟨z, put, done⟩ := put_trace room flag' pair (WarmTargets.fits_mono width wide)
  exact ⟨a, t, z, copy, an, ad, path, pair, put, done, (put.frame 33 (by decide)).trans gcd⟩

theorem proper_trace (room : 256 < W.hi) (flag : u 55 = 0)
    (px : 0 < u 56) (pd : 0 < u 57) (wx : bits (u 56) ≤ b) (wd : bits (u 57) ≤ b)
    (wide : b ≤ (W.env 0).width) (val : (u 56 : ℚ) / u 57 = q) :
    ∃ v, Trace W scratch guardPair u v (armFuel (u 56) (u 57)) ∧ PairAt v 56 q ∧
      v 33 = (Int.gcd (u 56) (u 57) : ℤ) := by
  obtain ⟨_, _, z, take, _, _, core, _, put, pair, gcd⟩ :=
    reduce_trace room flag px pd wx wd wide val
  have body := take.seq (core.seq (put.mono (by decide)))
  have off : ¬0 < u 55 := by omega
  have word : bits (u 55) ≤ (W.env 0).width := by rw [flag]; exact Nat.zero_le _
  have path := body.ifNonpos (r := r[55]) (a := .skip) off room word (by decide)
  refine ⟨_, path, pair.keep ?_, ?_⟩
  · intro i lo hi
    simp [Finsupp.update_apply, show ctl = 256 from rfl, show i ≠ 256 by omega]
  · simp [Finsupp.update_apply, show ctl = 256 from rfl, gcd]

/-- The raw fraction is only defined when the winning pivot exists. -/
def raw (C : Cache n) (h : ℕ) (p : Fraction) (xs : Fin (n-h) → ℚ) (s : ℚ)
    (ht : cut xs s n < n-h) : Fraction :=
  WindowStep.successor p (pivots C h ⟨cut xs s n, ht⟩) C.denominator n (Pick.choose xs s n)

def nextValue (xs : Fin (n-h) → ℚ) (s : ℚ) (ht : cut xs s n < n-h) :=
  Pick.nextVariance s (xs ⟨cut xs s n, ht⟩) n (Pick.choose xs s n)

/-- Both inputs to the gcd are bounded independently of its result. -/
theorem raw_bits (l : Room W a h C p H) (hi : Pick.choose xs s n ≤ Pick.count n)
    (ht : cut xs s n < n-h) :
    let r := raw C h p xs s ht
    bits r.num ≤ 12*H+5 ∧ bits r.den ≤ 7*H+5 := by
  let j : Fin (n-h) := ⟨cut xs s n, ht⟩
  have f := WindowStep.products l j hi
  refine ⟨?_, f.den⟩
  have bound {x y : ℤ} (hx : bits x ≤ 12*H+5) (hy : bits y ≤ 3*H) :
      bits (max x y) ≤ 12*H+5 := by
    rcases max_choice x y with eq | eq <;> rw [eq] <;> omega
  exact bound f.left f.right

theorem raw_ready (l : Room W a h C p H) (out : WindowStep.Output a h C p xs s u v)
    (ht : cut xs s n < n-h) :
    v 55 = 0 ∧ 0 < v 56 ∧ 0 < v 57 ∧ bits (v 56) ≤ 12*H+5 ∧ bits (v 57) ≤ 12*H+5 ∧
      (v 56 : ℚ) / v 57 = nextValue xs s ht := by
  obtain ⟨flag, px, pd, val, _⟩ := out.words.2.2.2 ht
  obtain ⟨wn, wd⟩ := raw_bits l out.chosen.answer.range.2 ht
  refine ⟨flag, px, pd, ?_, ?_, val⟩
  · rw [(out.pair ht).1]
    exact wn
  · rw [(out.pair ht).2]
    exact wd.trans (by omega)

#print axioms stop_trace
#print axioms reduce_trace
#print axioms proper_trace
#print axioms raw
#print axioms raw_bits
#print axioms raw_ready

end CVPRelease.NextNorm
