import ExactCVP.ReleaseVarianceRAMRuns

/-! # The empty branch needs only two input registers -/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open GaussRAM (Counted)

def emptyWrites : Finset ℕ := {210, 211, 212, 256} ∪ reserveWrites

variable {W : Window} {m : Memory} {p : ℕ}

theorem reserve_count (m : Memory) : Counted reserve m 12 (fun _ => True) := by
  have first : Counted (block limitOps) m 5 (fun _ => True) :=
    Counted.of_block limitOps rfl trivial
  exact first.seq fun _ _ => Counted.of_block strideOps rfl trivial

/-- Exact clock count for an empty scan. The old maximum, output area,
array bases, D and Q are all unrestricted. The stride is still computed. -/
theorem empty_exact (room : 256 < W.hi) (wide : width 0 0 p ≤ (W.env 0).width)
    (cut : m 251 = 0) (prec : m 255 = (p : ℤ)) :
    ExpLoop.Exact W text m 18 emptyWrites (fun u => u 210 = 0 ∧ u 211 = 0 ∧
      u 212 = 0 ∧ u 213 = 0 ∧ u 254 = (tapeBound 0 p : ℤ) ∧ u 255 = (p : ℤ)) := by
  let E : Finset ℕ := {210, 211, 212, 256}
  have start : ExpLoop.Exact W (block initOps) m 3 E
      (fun u => u 210 = 0 ∧ u 211 = 0 ∧ u 212 = 0) := by
    apply ExpLoop.Exact.of_block initOps
    · simp [initOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
        operands, Finsupp.update_apply, cut]
      omega
    · simp [E, initOps, writesIn, Named.Op.lower, writeAddress]
    · simp [initOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, cut]
  have first : ExpLoop.Exact W scan m 6 E
      (fun u => u 210 = 0 ∧ u 211 = 0 ∧ u 212 = 0) := by
    apply start.seq (F := E) (j := 3) (Finset.Subset.refl _) (Finset.Subset.refl _)
    rintro v _ ⟨count, idx, peak⟩
    have off : ¬ 0 < v 210 := by omega
    have word : bits (v 210) ≤ (W.env 0).width := by rw [count]; exact Nat.zero_le _
    have ctrl : ctl ∈ E := by decide
    refine ⟨_, Steps.whileDone (r := r[210]) off room word, ?_,
      (SameOutside.refl E v).update ctrl 1, prefixIn_whileDone off ctrl⟩
    simp [Finsupp.update_apply, show ctl = 256 from rfl, count, idx, peak]
  apply first.seq (j := 12) (F := reserveWrites) Finset.subset_union_left Finset.subset_union_right
  rintro u f ⟨counter, idx, peak⟩
  have p' := (f 255 (by decide)).trans prec
  have r := reserve_run (k := 0) (w := 0) room wide (Nat.zero_le _) p' peak
    ((f 251 (by decide)).trans cut)
  obtain ⟨z, path, ⟨stride, total⟩, fr, pre⟩ := (reserve_count u).exact_of_runs r
  exact ⟨z, path, ⟨(fr 210 (by decide)).trans counter, (fr 211 (by decide)).trans idx,
    (fr 212 (by decide)).trans peak, by simpa only [IntegerReverse.tapeBits, zero_mul,
      Nat.cast_zero] using total, stride, (fr 255 (by decide)).trans p'⟩, fr, pre⟩

/-- In particular the reservation is zero at zero precision and zero cut. -/
theorem empty_zero (cut : m 251 = 0) (prec : m 255 = 0) :
    Runs (window ⟨258, 258, 258, 258⟩ 0 0 0) text m 18 emptyWrites
      (fun u => u 212 = 0 ∧ u 213 = 0 ∧ u 254 = (tapeBound 0 0 : ℤ)) := by
  have l := tight (a := ⟨258, 258, 258, 258⟩) (k := 0)
    (by constructor <;> simp) 0 0
  exact (empty_exact l.room l.word cut prec).runs.result fun _ _ h => ⟨h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1⟩

#print axioms empty_exact
#print axioms empty_zero

end CVPRelease.VarianceRAM
