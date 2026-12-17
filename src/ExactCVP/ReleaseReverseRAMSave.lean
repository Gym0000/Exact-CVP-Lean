import ExactCVP.ReleaseReverseRAMControls

/-! # The indirect store and row advance -/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

def saveWrites (dst : ℕ) : Finset ℕ := {20, dst}
def nextWrites : Finset ℕ := {20, 21, 249}
def finishWrites (dst : ℕ) := saveWrites dst ∪ nextWrites

theorem finish_subset (dst : ℕ) : finishWrites dst ⊆ oneWrites dst := by
  intro j hj
  simp only [finishWrites, saveWrites, nextWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hj
  simp only [oneWrites, bankWrites, CenterRAM.callWrites, Finset.mem_union, CenterRAM.mem_writes,
    Finset.mem_insert, Finset.mem_singleton]
  omega

variable {W : Window} {a : Bases} {n k w p H Y row : ℕ} {m u : Memory} {q : ℚ}

theorem save_run (b : Layout W a n k w p H Y) (hk : k ≤ n) (i : Fin k)
    (h : Registers a n row i.val w p m) (small : bits (m 244) ≤ Y + outputGrowth n H p) :
    Runs W (block saveOps) m 2 (saveWrites (a.vec+i.val)) (fun v =>
      Registers a n row i.val w p v ∧ v (a.vec+i.val) = m 244 ∧
      bits (v (a.vec+i.val)) ≤ (W.env 0).width) := by
  have room := b.room
  have top := b.vecEnd
  have high := b.vecHigh
  have cv : ((a.vec : ℤ) + i.val).toNat = a.vec+i.val := by omega
  have wr : writesIn (saveWrites (a.vec+i.val)) saveOps m := by
    simp [saveOps, saveWrites, writesIn, Named.Op.lower, writeAddress, eval,
      Finsupp.update_apply, h.count, h.vecPtr, cv]
  have val : evalBlock saveOps m (a.vec+i.val) = m 244 := by
    simp [saveOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.count, h.vecPtr, cv]
  refine Runs.block saveOps ?_ wr ⟨h.frame ?_, val, val.symm ▸ small.trans b.output⟩
  · have base := address_word (w := W) (show a.vec ≤ W.hi by omega)
    have value := small.trans b.output
    have idx := address_word (w := W) (show i.val ≤ W.hi by omega)
    have dst := address_word (w := W) (show a.vec+i.val ≤ W.hi by omega)
    simp at base idx dst
    simp [saveOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, h.count, h.vecPtr, cv]
    omega
  · intro j lo hi
    apply evalBlock_frame wr
    simp only [saveWrites, Finset.mem_insert, Finset.mem_singleton]
    omega

theorem next_run (room : 256 < W.hi) (top : row + 2 + 2*n ≤ W.hi)
    (h : Registers a n row k w p m) :
    Runs W (block nextOps) m 4 nextWrites (Registers a n (row + (2+2*n)) k w p) := by
  have wr : writesIn nextWrites nextOps m := by
    simp [nextOps, nextWrites, writesIn, Named.Op.lower, writeAddress]
  have fr := evalBlock_frame wr
  refine Runs.block nextOps ?_ wr (h.move ?_ ?_ ((fr 251 (by decide)).trans h.count))
  · have two : bits (2 : ℤ) ≤ (W.env 0).width := address_word (i := 2) (by omega)
    have base := address_word (w := W) (show row ≤ W.hi by omega)
    have dim := address_word (w := W) (show n ≤ W.hi by omega)
    have dbl := address_word (w := W) (show n+n ≤ W.hi by omega)
    have stride := address_word (w := W) (show 2+(n+n) ≤ W.hi by omega)
    simp at base dim dbl stride
    simp [nextOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, h.dim, h.rowPtr]
    omega
  · intro j lo hi ne _
    apply fr
    simp only [nextWrites, Finset.mem_insert, Finset.mem_singleton]
    omega
  · simp [nextOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.dim, h.rowPtr, two_mul]

/-- Save the signed result and advance by the full row, including the
initial pair. The last iteration advances to the end of the table. -/
theorem finish_run (b : Layout W a n k w p H Y) (hk : k ≤ n) (i : Fin k)
    (h : Registers a n (rowAt a.rows n k (i.val+1)) i.val w p m)
    (small : bits (m 244) ≤ Y + outputGrowth n H p) :
    Runs W (.seq (block saveOps) (block nextOps)) m (2+4) (finishWrites (a.vec+i.val))
      (fun v => Registers a n (rowAt a.rows n k i.val) i.val w p v ∧
        v (a.vec+i.val) = m 244) := by
  apply (save_run b hk i h small).seq
  rintro u _ ⟨hu, val, _⟩
  apply (next_run b.room (b.atRow i).endRow hu).result
  intro v fr hv
  rw [rowAt_step a.rows n i]
  refine ⟨hv, (fr _ ?_).trans val⟩
  have := b.vecHigh
  simp only [nextWrites, Finset.mem_insert, Finset.mem_singleton]
  omega

#print axioms saveOps
#print axioms nextOps
#print axioms finish_run

end CVPRelease.ReverseRAM
