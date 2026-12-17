import ExactCVP.ReleaseWindowStepFetch

/-! # Signed maximum and the proper-cut execution -/

namespace CVPRelease.WindowStep

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Random (bits_mul_le)
open CVPBase
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized diagonals predecessors denominator)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction Represents Arrays pivots power fourth scaled)
open ExpLoop (Exact)

variable {m n h a i H : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window}

variable {xs : Fin (n-h) → ℚ}

theorem cross_exact (l : Room W a h C p H) (out : Chosen a h C p xs s u)
    (j : Fin (n-h)) (f : Fetched p (pivots C h j) C.denominator n u) :
    let b := pivots C h j
    let d := divisor b C.denominator n
    let w := PickScan.upper (positivePair p) n (Pick.choose xs s n)
    Exact W (block crossOps) u 7 handoffWrites
      (Compared (w.num*d) (b.num*w.den) (w.den*d)) := by
  intro b d w
  have vd : u 209 = (positivePair p).den := out.answer.source.vd
  apply Exact.of_block crossOps
  · have top := l.layout.room
    have wd := l.word
    have hi := out.answer.range.2
    obtain ⟨_, dy, pow⟩ := PickScan.pair_le.mp (l.pair hi)
    obtain ⟨square, quad, _⟩ := PickScan.powers_fit dy
    obtain ⟨pn,pd⟩ := positive_bits l
    obtain ⟨right, div, first, upper, left, _, _⟩ := products l j hi
    simp only [PickScan.upper, fourth] at upper left quad
    simp at dy pow
    simp [crossOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, out.answer.final.dy, out.num, vd,
      out.answer.saved.pow, f.divisorEq, f.right]
    omega
  · simp [crossOps, writesIn, Named.Op.lower, writeAddress, handoffWrites]
  · constructor <;> simp [crossOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      out.answer.final.dy, out.num, vd, out.answer.saved.pow, f.divisorEq, f.right, f.flag,
      b, d, w, PickScan.upper, fourth]

theorem max_exact {x y d : ℤ} (top : 256 < W.hi) (c : Compared x y d u)
    (wx : bits x ≤ (W.env 0).width) (wd : bits (y-x) ≤ (W.env 0).width) :
    Exact W chooseMax u 3 handoffWrites
      (fun v => v 55 = 0 ∧ v 56 = max x y ∧ v 57 = d) := by
  have diff := c.diff
  have guard : bits (u 66) ≤ (W.env 0).width := by rw [diff]; exact wd
  by_cases pos : 0 < u 66
  · have safe : safeBlock W raiseOps u := by
      simp [raiseOps, safeBlock, safeOp, Named.Op.lower, instruction, operands,
        memoryAddresses, c.left]
      omega
    have wr : writesIn handoffWrites raiseOps u := by
      simp [raiseOps, writesIn, Named.Op.lower, writeAddress, handoffWrites]
    have tr : Build.Trace W handoffWrites (block raiseOps) u (evalBlock raiseOps u) 2 :=
      ⟨Steps.block raiseOps safe, evalBlock_frame wr, prefixIn_block raiseOps safe wr⟩
    have path := tr.ifPos (r := r[66]) (b := .skip) pos top guard
    refine ⟨_, path.steps, ?_, path.frame, path.writes⟩
    simp [raiseOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, c.left,
      c.diff, c.den, max_eq_right (show x ≤ y by omega)]
  · have tr := (Build.Trace.skip W handoffWrites u).ifNonpos (r := r[66])
      (a := block raiseOps) pos top guard (by decide)
    refine ⟨_, tr.steps, ?_, tr.frame, tr.writes⟩
    simp [show ctl = 256 from rfl, Finsupp.update_apply, c.left, c.flag, c.den,
      max_eq_left (show y ≤ x by omega)]

/-- Concrete data on the proper branch, with no semantic assumptions
on the source beyond the postcondition of the search. -/
theorem advance_exact (l : Room W a h C p H) (high : 257 ≤ a)
    (out : Chosen a h C p xs s u) (ht : cut xs s n < n-h) :
    let j : Fin (n-h) := ⟨cut xs s n, ht⟩
    let q := successor p (pivots C h j) C.denominator n (Pick.choose xs s n)
    Exact W advance u 22 handoffWrites
      (fun v => v 55 = 0 ∧ v 56 = q.num ∧ v 57 = q.den) := by
  intro j q
  apply (locate_exact l out).seq (j := 19) (Finset.Subset.refl _) (Finset.Subset.refl _)
  intro v f loc
  have ov := out.frame high f
  apply (fetch_exact l high ov j loc).seq (j := 10) (Finset.Subset.refl _) (Finset.Subset.refl _)
  intro z g read
  apply (cross_exact l (ov.frame high g) j read).seq (j := 3)
    (Finset.Subset.refl _) (Finset.Subset.refl _)
  intro _ _ c
  have wd := l.word
  have sizes := products l j out.answer.range.2
  exact max_exact l.layout.room c (sizes.left.trans (by omega)) (sizes.diff.trans (by omega))

#print axioms cross_exact
#print axioms max_exact
#print axioms advance_exact

end CVPRelease.WindowStep
