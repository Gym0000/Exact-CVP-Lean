import ExactCVP.ReleaseColumnRAMTrace

/-!
# A common countdown for the two copies

Each iteration proves the two effective addresses and the current source
word before the load. The destination may contain arbitrary signed words.
-/

namespace CVPRelease.ColumnRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)

variable {W : Window} {v u z : Memory} {k p q d a b : ℕ} {r : Fin 256}
  {x : Fin d → ℤ} {ops : Ops}

structure Live (v : Memory) (k : ℕ) : Prop where
  one : v 20 = 1
  count : v 21 = ↑k

structure Addresses (v : Memory) (a b : ℕ) : Prop where
  src : v 22 = ↑a
  dest : v 23 = ↑b

theorem start_trace (room : 256 < W.hi) (hd : d ≤ W.hi) (hr : 20 < r.val)
    (count : v r.val = ↑d) :
    ∃ u, Trace W (block (startOps r)) v u 2 work ∧ Live u d := by
  have lt := r.isLt
  have ne : r.val ≠ 20 := hr.ne'
  have wd : addressBits d ≤ (W.env 0).width := address_word hd
  have one : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W (startOps r) v := by
    simp [startOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, ne, count, wd, one]
    omega
  have wr : writesIn work (startOps r) v := by
    simp [startOps, writesIn, Named.Op.lower, writeAddress, mem_work]
  refine ⟨_, Trace.ofBlock _ safe wr, ?_⟩
  constructor <;> simp [startOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, ne, count]

theorem move_trace {value : ℤ} (ha : a < W.hi) (lo : 256 < b) (hb : b < W.hi)
    (ptr : Addresses v a b) (cell : v a = value) (width : bits value ≤ (W.env 0).width) :
    ∃ u, Trace W (block moveOps) v u 2 {22,b} ∧ u b = value := by
  have wa : addressBits a ≤ (W.env 0).width := address_word ha.le
  have wb : addressBits b ≤ (W.env 0).width := address_word hb.le
  have safe : safeBlock W moveOps v := by
    simp [moveOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, memoryAddresses,
      operands, Finsupp.update_apply, ptr.src, ptr.dest, cell, width, wa, wb]
    omega
  have wr : writesIn {22,b} moveOps v := by
    simp [moveOps, writesIn, Named.Op.lower, writeAddress, eval, Finsupp.update_apply, ptr.dest]
  refine ⟨_, Trace.ofBlock _ safe wr, ?_⟩
  simp [moveOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, ptr.src, ptr.dest, cell]

/-- The address computation only writes the low work bank. The frame
hypothesis in this rule is relative to the start of this particular copy. -/
def Indexes (W : Window) (ops : Ops) (v : Memory) (q : ℕ) (x : Fin d → ℤ)
    (read : Fin d → ℕ) : Prop :=
  ∀ (i : Fin d) u, SameOutside (gatherWrites q d) v u → Live u (i.val+1) →
    ∃ z, Trace W (block ops) u z ops.length work ∧ Live z i.val ∧
      Addresses z (read i) (q+i.val) ∧ read i < W.hi ∧ z (read i) = x i ∧
      bits (x i) ≤ (W.env 0).width

variable {read : Fin d → ℕ}

structure Copying (v : Memory) (q : ℕ) (x : Fin d → ℤ) (k : ℕ) (u : Memory) : Prop where
  frame : SameOutside (gatherWrites q d) v u
  live : Live u k
  filled : ∀ i : Fin d, k ≤ i.val → u (q+i.val) = x i

theorem gather_ctl : ctl ∈ gatherWrites q d := mem_gather.mpr (.inl (.inr rfl))

theorem Copying.control (h : Copying v q x k u) (lo : 256 < q) :
    Copying v q x k (u.update ctl 1) := by
  refine ⟨h.frame.update gather_ctl 1, ⟨?_,?_⟩, ?_⟩
  · simp [Finsupp.update_apply, show ctl = 256 from rfl, h.live.one]
  · simp [Finsupp.update_apply, show ctl = 256 from rfl, h.live.count]
  · intro i hi
    have ne : q + i.val ≠ 256 := by omega
    simp [Finsupp.update_apply, show ctl = 256 from rfl, ne, h.filled i hi]

theorem Copying.step (h : Copying v q x (k+1) u) (lo : 256 < q) (hi : q+d ≤ W.hi)
    (index : Indexes W ops v q x read) (hk : k < d) :
    ∃ z, Trace W (.seq (block ops) (block moveOps)) u z (ops.length+2) (gatherWrites q d) ∧
      Copying v q x k z := by
  let i : Fin d := ⟨k,hk⟩
  obtain ⟨w, addr, live, ptr, bound, word, wide⟩ := index i u h.frame h.live
  have low : 256 < q+i.val := by omega
  obtain ⟨z, put, out⟩ := move_trace bound low (by omega) ptr word wide
  have sub : ({22,q+i.val} : Finset ℕ) ⊆ gatherWrites q d := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rw [mem_gather]
    omega
  have path := (addr.enlarge Finset.subset_union_left).seq (put.enlarge sub)
  refine ⟨z, path, h.frame.trans path.frame, ⟨?_, ?_⟩, ?_⟩
  · exact (put.frame _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans
      live.one
  · exact (put.frame _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans
      live.count
  · intro j hj
    by_cases eq : j = i
    · subst j
      exact out
    · have ne : j.val ≠ i.val := fun e => eq (Fin.ext e)
      rw [put.frame _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        addr.frame _ (by rw [mem_work]; omega)]
      exact h.filled j (by change j.val ≠ k at ne; omega)

theorem gather_trace (lo : 256 < q) (hi : q+d ≤ W.hi) (hr : 20 < r.val)
    (count : v r.val = ↑d) (index : Indexes W ops v q x read) :
    ∃ u, Trace W (gather r ops) v u (gatherTicks d ops.length) (gatherWrites q d) ∧
      Edge.RowAt u q x := by
  have room : 256 < W.hi := by omega
  have hd : d ≤ W.hi := by omega
  obtain ⟨w, init, live⟩ := start_trace room hd hr count
  have head := init.enlarge (show work ⊆ gatherWrites q d from Finset.subset_union_left)
  have start : Copying v q x d w := ⟨head.frame, live, fun i hi => (i.isLt.not_ge hi).elim⟩
  obtain ⟨u, loop, done⟩ := Trace.countdown (r := 21) (I := Copying v q x)
    (b := .seq (block ops) (block moveOps)) (j := ops.length + 2) room gather_ctl hd
    (fun _ _ h => h.live.count) (fun _ _ h => h.control lo)
    (fun _ _ hk h => h.step lo hi index hk) start
  exact ⟨u, head.seq loop, fun i => done.filled i (Nat.zero_le _)⟩

#print axioms move_trace
#print axioms gather_trace
end CVPRelease.ColumnRAM
