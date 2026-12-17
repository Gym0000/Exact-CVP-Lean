import ExactCVP.ReleaseBlockABI
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleaseShiftBlockExamples

/-!
# Physical signed minimum normalization

The closed, coin-free `text` occupies 244 instructions at any placement.
It reads the dimension from 210, the source from 254 and the destination
from 212. Both arrays consist of three adjacent row-major squares, in
AB, BC, CA order. No workspace or destination value is prescribed.

* `normalize_run` computes and applies each minimum on the machine. The
  two countdowns per square take at most 39 instructions per entry plus
  a fixed overhead. The row index of CA is the low digit k.
* `setup_run` takes the resulting maximum in 35 and uses the imported
  binary counters to compute the five physical setup outputs.
* `shift_run` and `resident_run` give the composed library contract with
  a caller-specified or input-derived window. `shift_from_memory` reads
  the logical matrices directly from the entry memory.
* `shift_placed` and `resident_placed` give the charged deterministic
  execution in an arbitrary caller. `Placed.preserves` protects the
  original arrays and descriptors at every prefix. `Placed.intermediate`
  bounds changed words without restricting untouched memory.

For E = w + 3*(N.log2+1) + 2, the instruction budget is
117*N² + 33*E + 132. Each encoded cell uses at most E magnitude bits.
The working width is E+8 plus the address allowance of the window.
The prefix write set is the destination and 20–35, 211, 214, 218,
240, 249 and 256. The source and destination can be adjacent.
-/

namespace CVPRelease.ShiftBlock

open CVP.Checks.AVW CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib

/-- Expanded contract with the same return memory and count for the
functional result, charged steps, write prefix and operand bounds. -/
theorem complete {m : Memory} {N src base w : ℕ} {A B C : HighBits.Edge N}
    (pos : 0 < N) (hs : 256 < src) (hb : 256 < base)
    (sep : Disjoint (rg src (3*(N*N))) (rg base (3*(N*N))))
    (dim : m 210 = (N : ℤ)) (source : m 254 = (src : ℤ)) (dest : m 212 = (base : ℤ))
    (input : BlockABI.SignedAt m src A B C)
    (fa : ∀ i j, bits (A i j) ≤ w) (fb : ∀ i j, bits (B i j) ≤ w)
    (fc : ∀ i j, bits (C i j) ≤ w) :
    let W := window src base w N
    let x := encode A B C
    let h := height x
    ∃ u k, Steps W text m u k ∧ k ≤ 117 * (N*N) + 33 * (w + 3*(N.log2+1) + 2) + 132 ∧
      PrefixIn text m k (writes base N) ∧ SameOutside (writes base N) m u ∧
      ReadsIn W text m k ∧ BlockABI.SignedAt u src A B C ∧ BlockABI.Encoded u base x ∧
      u 210 = (N : ℤ) ∧ u 254 = (src : ℤ) ∧ u 212 = (base : ℤ) ∧
      u 35 = (highest x : ℤ) ∧ u 240 = (h : ℤ) ∧ u 211 = (padSize N h : ℤ) ∧
      u 214 = ((2^(h+3) : ℕ) : ℤ) ∧ u 249 = (Walk.multiplierBits N h : ℤ) ∧
      u 218 = (Vote.repetitions (Signed.precision h) : ℤ) ∧ h ≤ edgeWidth w N := by
  intro W x h
  obtain ⟨u,k,path,count,res,frame,pre,reads⟩ := shift_checked pos (window_layout hs hb sep)
    ⟨dim,source,dest⟩ input fa fb fc (window_width ..)
  exact ⟨u,k,path,count,pre,frame,reads,res.source,res.encoded,
    res.regs.dim,res.regs.srcPtr,res.regs.basePtr,res.peak,res.outputs.height,
    res.outputs.side,res.outputs.denom,res.outputs.mult,res.outputs.reps,res.heightBound⟩

#print axioms text
#print axioms program
#print axioms ticks
#print axioms width
#print axioms window
#print axioms clean
#print axioms program_length
#print axioms mem_writes
#print axioms writes_card
#print axioms shift_run
#print axioms shift_from_memory
#print axioms resident_run
#print axioms shift_placed
#print axioms resident_placed
#print axioms Placed.intermediate
#print axioms Placed.preserves
#print axioms Result.cell_bits
#print axioms Result.output_bits
#print axioms complete

end CVPRelease.ShiftBlock
