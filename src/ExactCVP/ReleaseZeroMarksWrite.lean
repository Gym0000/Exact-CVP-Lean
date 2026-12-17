import ExactCVP.ReleaseZeroMarksReserve

/-! # Explicit zero writes for a dirty destination

Register 101 counts remaining words. The store after decrement clears the
next word immediately below the already cleared suffix.
-/

namespace CVPRelease.ZeroMarks

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LeafBatch (Row Header)
open CVPRelease.Flow (Segment Exit)
open CVP.BinaryFiber
open Guest (Clean)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open Chunks (Access indirect blockLog)

variable {m v : Memory} {F n u j i : ℕ}

def wipeOps : Ops :=
  [.sub r[101] r[101] r[103], .add r[104] r[102] r[101],
   .const r[105] 0, .store r[104] r[105]]

def writeZeros : Text := .seq reserve (.whilePos r[101] (block wipeOps))

def writeTicks (n u : ℕ) := 6 + (u*n * (4+3) + 3)

def writeSet (F n u : ℕ) : Finset ℕ :=
  registers ∪ {104,105,256} ∪ rg F (u*n)

def visits (F : ℕ) {b : ℕ} (i : Fin b) : Edge.Log :=
  [none,none,none,some (.write (F+i.val) 0)]

def writeLog (F n u : ℕ) : Edge.Log :=
  List.replicate 6 none ++ Edge.loopLog (visits F) (u*n) le_rfl

theorem write_size : (lowered writeZeros).size = 15 := rfl
theorem write_clean : coinFree (lowered writeZeros) = true := rfl

theorem writeLog_length (F n u : ℕ) : (writeLog F n u).length = writeTicks n u := by
  rw [writeLog,List.length_append,List.length_replicate,
    Edge.loopLog_length (ticks := 4) (fun _ => rfl)]
  rfl

theorem stores (F n u : ℕ) : (writeLog F n u).filterMap id =
    (List.range (u*n)).reverse.map (fun i => Access.write (F+i) 0) := by
  have loop (j : ℕ) (hj : j ≤ u*n) :
      (Edge.loopLog (visits F) j hj).filterMap id =
        (List.range j).reverse.map (fun i => Access.write (F+i) 0) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Edge.loopLog,List.range_succ,List.reverse_append]
      simp only [List.filterMap_append,ih (Nat.le_of_succ_le hj)]
      simp [visits]
  exact loop _ le_rfl

theorem writeSet_out (hi : 256 < i) (away : i < F ∨ stop F n u ≤ i) :
    i ∉ writeSet F n u := by
  simp only [writeSet,registers,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,mem_rg]
  unfold stop at away
  omega

structure Clearing (F n u j : ℕ) (m : Memory) : Prop where
  header : Header F u n m
  cursor : m 219 = (stop F n u : ℤ)
  one : m 103 = 1
  left : m 101 = (j : ℤ)
  cleared : ∀ i, j ≤ i → i < u*n → m (F+i) = 0

theorem Clearing.control (hi : 256 < F) (a : Clearing F n u j m) :
    Clearing F n u j (m.update ctl 1) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · simpa [Finsupp.update_apply,show ctl = 256 from rfl] using a.header.count
  · simpa [Finsupp.update_apply,show ctl = 256 from rfl] using a.header.ptr
  · simpa [Finsupp.update_apply,show ctl = 256 from rfl] using a.header.rank
  · simpa [Finsupp.update_apply,show ctl = 256 from rfl] using a.cursor
  · simpa [Finsupp.update_apply,show ctl = 256 from rfl] using a.one
  · simpa [Finsupp.update_apply,show ctl = 256 from rfl] using a.left
  · intro l b h
    rw [Finsupp.update_apply,ite_eq_right (show F+l ≠ ctl by change F+l ≠ 256; omega)]
    exact a.cleared l b h

theorem Clearing.dec (a : Clearing F n u (j+1) m) : m 101 - m 103 = (j : ℤ) := by
  rw [a.left,a.one]
  omega

theorem wipe_exact (hi : 256 < F) (lt : j < u*n) (a : Clearing F n u (j+1) m) :
    ∃ v, Edge.ExactRun (window F n u) (block wipeOps) m v 4 (writeSet F n u) ∧
      Clearing F n u j v := by
  let w := window F n u
  have top : w.hi = F+u*n+n+u := rfl
  have ptr : (↑F + (j : ℤ)).toNat = F+j := by omega
  have safe : safeBlock w wipeOps m := by
    have one : 1 ≤ (w.env 0).width := address_word (i := 1) (by omega)
    have base := address_word (w := w) (i := F) (by omega)
    have left := address_word (w := w) (i := j) (by omega)
    have on : bits (m 101) ≤ (w.env 0).width := by rw [a.left]; exact address_word (by omega)
    have sum : bits ((F : ℤ)+j) ≤ (w.env 0).width := by
      rw [← Nat.cast_add]
      exact address_word (by omega)
    simp [wipeOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,
      operands,Finsupp.update_apply,a.dec,a.header.ptr,ptr]
    simp at base left
    rw [a.one]
    have ho : bits 1 ≤ (w.env 0).width := one
    omega
  have wr : writesIn (writeSet F n u) wipeOps m := by
    simp [wipeOps,writesIn,Named.Op.lower,writeAddress,eval,Finsupp.update_apply,
      a.dec,a.header.ptr,ptr,writeSet,registers,mem_rg]
    omega
  refine ⟨_,Edge.ExactRun.ofBlock wipeOps safe wr,⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩⟩
  · simp [wipeOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,a.dec,a.header.ptr,ptr,
      show 100 ≠ F+j by omega,a.header.count]
  · simp [wipeOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,a.dec,a.header.ptr,ptr,
      show 102 ≠ F+j by omega]
  · simp [wipeOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,a.dec,a.header.ptr,ptr,
      show 248 ≠ F+j by omega,a.header.rank]
  · simp [wipeOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,a.dec,a.header.ptr,ptr,
      show 219 ≠ F+j by omega,a.cursor]
  · simp [wipeOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,a.dec,a.header.ptr,ptr,
      show 103 ≠ F+j by omega]
    exact a.one
  · simp [wipeOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,a.dec,a.header.ptr,ptr,
      show 101 ≠ F+j by omega]
  · intro l b h
    simp [wipeOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,a.dec,a.header.ptr,ptr,
      show F+l ≠ 101 by omega,show F+l ≠ 104 by omega,show F+l ≠ 105 by omega]
    intro ne
    exact a.cleared l (by omega) h

theorem wipe_observed (l : Fin (u*n)) (a : Clearing F n u (l.val+1) m) :
    Edge.Observed (block wipeOps) m (visits F l) := by
  apply Edge.Observed.ops wipeOps (by simp [wipeOps,Named.Op.lower])
  simp [wipeOps,blockLog,Named.Op.lower,instruction,indirect,eval,visits,
    Finsupp.update_apply,a.dec,a.header.ptr,show (↑F + (l.val : ℤ)).toNat = F+l.val by omega]

/-- Every word in the interval may be dirty, including the first one.
There is no assumption on any word following the interval either. -/
theorem write_exact (hi : 256 < F) (a : Args F n u m) :
    ∃ v, Edge.ExactRun (window F n u) writeZeros m v (writeTicks n u) (writeSet F n u) ∧
      Clearing F n u 0 v ∧ WordsAt v F ((zeros n u).flatMap vw) ∧
      Edge.Observed writeZeros m (writeLog F n u) := by
  obtain ⟨v,e,h,obs⟩ := prepare_exact hi a
  have first := e.enlarge (show registers ⊆ writeSet F n u from
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
  have init : Clearing F n u (u*n) v :=
    ⟨h.header,h.cursor,h.one,h.left,fun _ b c => False.elim (by omega)⟩
  have room : ctl < (window F n u).hi := by change 256 < F+u*n+n+u; omega
  have ctrl : ctl ∈ writeSet F n u := by simp [writeSet,show ctl = 256 from rfl]
  have bound : u*n ≤ (window F n u).hi := by change u*n ≤ F+u*n+n+u; omega
  have step (j : ℕ) (s : Memory) (b : j < u*n) (x : Clearing F n u (j+1) s) :=
    wipe_exact hi b x
  have test (j : ℕ) (s : Memory) (x : Clearing F n u j s) := x.left
  have stable (j : ℕ) (s : Memory) (x : Clearing F n u j s) := x.control hi
  obtain ⟨z,loop,out,_⟩ := Edge.ExactRun.countdown (r := r[101]) (I := Clearing F n u)
    room ctrl bound test stable step init
  have log := Edge.Observed.countdown (reg := r[101]) (I := Clearing F n u)
    (f := visits F) (fun _ => rfl : ∀ l : Fin (u*n), (visits F l).length = 4)
    test stable step (fun l _ x => wipe_observed l x) init
  exact ⟨z,first.seq loop,out,zeros_words (fun l b => out.cleared l (Nat.zero_le _) b),
    obs.seq first rfl log⟩

theorem write_runs (hi : 256 < F) (a : Args F n u m) :
    Runs (window F n u) writeZeros m (writeTicks n u) (writeSet F n u)
      (fun v => Header F u n v ∧ v 219 = (stop F n u : ℤ) ∧
        LeafBatch.read n v = zeros n u ∧ WordsAt v F ((zeros n u).flatMap vw)) := by
  obtain ⟨_,e,h,w,_⟩ := write_exact hi a
  exact e.runs ⟨h.header,h.cursor,h.header.read (zeros_length ..) w,w⟩

#print axioms writeZeros
#print axioms writeTicks
#print axioms write_exact
#print axioms stores
#print axioms write_runs

end CVPRelease.ZeroMarks
