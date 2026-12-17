import ExactCVP.ReleaseFlagLayout
import ExactCVP.ReleaseCutGram
import ExactCVP.ReleaseGramRebase
import ExactCVP.ReleaseProjectRowsBoundary

/-!
# Charged projected-query frontend of the greedy loop

`program pc` is a single 132-instruction falling-through fragment. It installs
the cut arguments from the flag header and calls `CutGram.cutProgram` at
`pc+5`. It saves the actual scale before calling the rectangular transpose
at `pc+95`. The output is the signed suffix in row order.

For r = n-k the source is a.free + k*m. The r extra input words are the
first r entries of the projected target. The output begins at
q = a.free + n*m + r and the next free address is q + m*r + r. The
remaining target entries may be overwritten. Only registers 230, 231,
232, 235 and 239 are published to the next query phase.

* `certified` is the composable contract on memory.
* `placed` identifies the same return memory in a live arbitrary host.
* `release` exposes the physical output, projection, selection, frame,
  exact instruction bill, polynomial cost and continuation together.
* `Execution.calls` splits that execution at both library calls.
* `rate` gives the closed instruction count and `fee_poly` bounds its price.
-/

namespace CVPRelease.ProjectRows

open LinftySVP.Algorithm (State Program run bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open GramRebase (projected scale)
open CVP.Parameters (Schedule)

variable {a : Bases} {c : Schedule} {L m n k w : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A : Spec.Basis m n} {t : Fin m → ℚ}
    {P : Program} {s z : State} {hn : n ≤ m}

/-- The exact extent of the auxiliary copy. In particular its final
word is immediately before the frontier published in register 239. -/
theorem Execution.trailer_at (h : Execution P s z a X y D k w hn)
    (lay : Layout L m n a) :
    Edge.RowAt z.mem (q a m n k + m*(n-k)) (trailer X y k hn) ∧
    frontier a m n k = q a m n k + m*(n-k) + (n-k) := by
  obtain ⟨_, _, _, _, calls⟩ := h.calls
  constructor
  · intro j
    have high : 257 < q a m n k := by
      have := free_high lay
      unfold q source
      omega
    exact (calls.memory.publish.frame _ (by
      simp only [exportRegs, Finset.mem_insert, Finset.mem_singleton]
      omega)).trans (calls.memory.cache.target j)
  · rw [frontier, words, Nat.mul_comm m, Nat.add_assoc]

/-- End-to-end theorem for one strict cut. The representation and size
hypotheses refer only to the original packed array and denominator.
The caller supplies neither derived addresses nor initialized scratch. -/
theorem release (header : Header c L m n D a k s.mem) (lay : Layout L m n a)
    (data : GramRAM.Packed s.mem a.cols X y) (unused : Guest.Clean a.free s.mem)
    (hk : k < n) (hn : n ≤ m) (rep : GramRebase.Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (small : GramRAM.Small w X y) (denBits : bits D ≤ w)
    (live : s.halted = false) (here : At P s.pc (program s.pc)) :
    let r := n-k
    let N := ticks m n k
    let E := writes a m n k
    ∃ z, Execution P s z a X y D k w hn ∧
      Runs (window a m n k w) projectText s.mem N E
        (fun u => u = z.mem ∧ Result c L a X y D k w A u) ∧
      PrefixIn projectText s.mem N E ∧
      run P N s = PMF.pure z ∧ z.pc = s.pc+132 ∧ z.halted = false ∧
      (∀ j < N, ∀ v ∈ (run P j s).support, s.pc ≤ v.pc ∧ v.pc < s.pc+132) ∧
      DenomRAM.Billed P s z N ∧ z.time ≤ s.time + fee a m n k w s.pc ∧
      fee a m n k w s.pc ≤ 6800*(m+n+w+a.free.size+s.pc.size+9)^7 ∧
      SameOutside E s.mem z.mem ∧
      (∀ j ≤ N, ∀ v ∈ (run P j s).support, SameOutside E s.mem v.mem ∧
        Preserved a m n k s.mem v.mem ∧ Guest.Clean (frontier a m n k) v.mem) ∧
      Header c L m n D a k z.mem ∧ GramRAM.Packed z.mem a.cols X y ∧
      z.mem 230 = (m : ℤ) ∧ z.mem 231 = (r : ℤ) ∧ z.mem 232 = (q a m n k : ℤ) ∧
      z.mem 235 = D * (GramCore.run X y k).denom ∧ 0 < z.mem 235 ∧
      z.mem 239 = (frontier a m n k : ℤ) ∧ Guest.Clean (z.mem 239).toNat z.mem ∧
      Edge.TableAt z.mem (q a m n k) (projected X y k) ∧
      readRows z.mem m r = projected X y k ∧
      QueryRAM.Represents (projected X y k) (scale X y D k) (Projector.image A k) ∧
      ShortestRAM.Cleared (Projector.image A k) (projected X y k) (scale X y D k : ℚ) ∧
      ∀ fuel, run P (N+fuel) s = run P fuel z := by
  intro r N E
  obtain ⟨z, h, cert, pre, law, pc, running, fr, _, out, cost, _⟩ :=
    placed header lay data unused hk hn rep full small denBits live here
  refine ⟨z, h, cert, pre, law, pc, running, h.before, h.bill, cost, fee_poly hk.le,
    fr, ?_, out.header, out.original, out.rows, out.cols, out.base, out.toOutput.product,
    out.readback.1, out.next, out.readback.2.1, out.table, out.toOutput.read, out.represents,
    out.cleared, h.resume⟩
  intro j hj v hv
  obtain ⟨_, same, keep, _⟩ := h.frames lay hk hj hv
  exact ⟨same, keep, keep.clean unused⟩

#print axioms projectText
#print axioms program
#print axioms clean
#print axioms size
#print axioms length
#print axioms source
#print axioms words
#print axioms q
#print axioms frontier
#print axioms q_eq
#print axioms cut_end
#print axioms ticks
#print axioms fee
#print axioms rate
#print axioms fee_poly
#print axioms certified
#print axioms placed
#print axioms Execution.bounds
#print axioms Execution.trailer_at
#print axioms release
#print axioms Boundary.zero_cut
#print axioms Boundary.rectangular
#print axioms Boundary.last_column
end CVPRelease.ProjectRows
