import ExactCVP.ReleaseColumnRAMTranspose

/-!
# Exact load and store schedule for the standalone cache

An observation is indexed by a real tick, including tests and transfers.
In particular, writing a zero into an already zero slot counts as a store.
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

open Edge (Log Observed loopLog)
open Chunks (Access blockLog indirect)

variable {W : Window} {v u : Memory} {m n p q d a b : ℕ} {r : Fin 256}
  {x : Fin d → ℤ} {ops : Ops} {read : Fin d → ℕ} {X : Split.IntTable m n} {t : Fin m → ℤ}

def visitLog (a q : ℕ) (read : Fin d → ℕ) (x : Fin d → ℤ) (i : Fin d) : Log :=
  List.replicate a none ++ [some (.read (read i) (x i)), some (.write (q+i.val) (x i))]

def gatherLog (a q : ℕ) (read : Fin d → ℕ) (x : Fin d → ℤ) : Log :=
  [none,none] ++ loopLog (visitLog a q read x) d le_rfl

def transposeLog (p q : ℕ) (X : Split.IntTable m n) (t : Fin m → ℤ) : Log :=
  List.replicate 5 none ++
    (gatherLog 7 q (fun i : Fin (n*m) => p+sourceOffset i) (fun i => X i.modNat i.divNat) ++
     gatherLog 3 (q+n*m) (fun i => p+m*n+i.val) t)

theorem visit_length (i : Fin d) : (visitLog a q read x i).length = a+2 := by
  simp [visitLog]

theorem gather_length (a q : ℕ) (read : Fin d → ℕ) (x : Fin d → ℤ) :
    (gatherLog a q read x).length = gatherTicks d a := by
  rw [gatherLog, List.length_append, Edge.loopLog_length visit_length]
  rfl

theorem transposeLog_length (p q : ℕ) (X : Split.IntTable m n) (t : Fin m → ℤ) :
    (transposeLog p q X t).length = transposeTicks m n := by
  rw [transposeLog, List.length_append, List.length_append, gather_length, gather_length]
  rfl

theorem move_observed {value : ℤ} (ptr : Addresses u a b) (cell : u a = value) :
    Observed (block moveOps) u [some (.read a value), some (.write b value)] := by
  apply Observed.ops _ (by simp [moveOps, Named.Op.lower])
  simp [moveOps, blockLog, Named.Op.lower, instruction, eval, Finsupp.update_apply,
    indirect, ptr.src, ptr.dest, cell]

theorem gather_observed (lo : 256 < q) (hi : q+d ≤ W.hi) (hr : 20 < r.val)
    (count : v r.val = ↑d) (index : Indexes W ops v q x read)
    (direct : ∀ u, Observed (block ops) u (List.replicate ops.length none)) :
    Observed (gather r ops) v (gatherLog ops.length q read x) := by
  obtain ⟨w, init, live⟩ := start_trace (W := W) (by omega) (by omega) hr count
  have head : Observed (block (startOps r)) v [none,none] :=
    Observed.ops _ (by simp [startOps, Named.Op.lower]) rfl
  have start : Copying v q x d w :=
    ⟨init.frame.mono Finset.subset_union_left, live, fun i h => (i.isLt.not_ge h).elim⟩
  apply head.seq init.toExactRun rfl
  apply Observed.countdown (W := W) (E := gatherWrites q d) (reg := 21)
    (I := Copying v q x) (f := visitLog ops.length q read x) (ticks := ops.length+2)
    visit_length (fun _ _ h => h.live.count) (fun _ _ h => h.control lo) _ _ start
  · intro i s hi' h
    obtain ⟨z, path, next⟩ := h.step lo hi index hi'
    exact ⟨z, path.toExactRun, next⟩
  · intro i s h
    obtain ⟨u, addr, _, ptr, _, cell, _⟩ := index i s h.frame h.live
    exact (direct s).seq addr.toExactRun List.length_replicate (move_observed ptr cell)

/-- Every cache access in every embedding, with the signed word as well
as the effective address. No indirect read is made from the new cache. -/
theorem transpose_observed (lay : Layout W p m n) (src : Source p X t v)
    (matrix : Edge.FitsTable W.width X) (target : Edge.Fits W.width t) :
    Observed transposeText v (transposeLog p (p+(m*n+m)) X t) := by
  let q := p+(m*n+m)
  have hp := lay.high
  have high : 256 < q := by unfold q; omega
  have hi : q+(m*n+m) ≤ W.hi := lay.stop
  have eq := Nat.mul_comm n m
  obtain ⟨a, init, ptr⟩ := pointer_trace lay src.args
  have source := src.keep hp (init.frame.mono Finset.subset_union_left)
  have setup : Observed (block pointerOps) v (List.replicate 5 none) :=
    Observed.ops _ (by simp [pointerOps, Named.Op.lower]) rfl
  have cols := gather_observed (r := 213) high (by omega) (by decide)
    (show a 213 = ↑(n*m) by rw [eq, ptr.count]) (matrix_indexes lay rfl source ptr matrix)
    (fun _ => Observed.ops _ (by simp [matrixOps, Named.Op.lower]) rfl)
  obtain ⟨b, first, _⟩ := matrix_gather lay (q := q) rfl source ptr matrix
  have sub : gatherWrites q (n*m) ⊆ transposeWrites q (m*n+m) := by
    intro i h
    rw [mem_gather] at h
    rw [mem_transpose]
    omega
  have keep := source.keep hp (first.frame.mono sub)
  have ptr' := ptr.keep high first.frame
  have rhs := gather_observed (r := 204) (by omega) (by omega) (by decide)
    keep.args.rows (target_indexes lay (q := q) rfl keep ptr' target)
    (fun _ => Observed.ops _ (by simp [targetOps, Named.Op.lower]) rfl)
  exact setup.seq init.toExactRun rfl (cols.seq first.toExactRun (gather_length ..) rhs)

theorem gather_stores (a q : ℕ) (read : Fin d → ℕ) (x : Fin d → ℤ) :
    (gatherLog a q read x).filterMap DenomRAM.storeAddress =
      (List.range d).reverse.map (q + ·) := by
  have skip : (List.replicate a (none : Option Access)).filterMap DenomRAM.storeAddress = [] := by
    induction a with
    | zero => rfl
    | succ a ih => rw [List.replicate_succ]; exact ih
  have loop (j : ℕ) (hj : j ≤ d) :
      (loopLog (visitLog a q read x) j hj).filterMap DenomRAM.storeAddress =
        (List.range j).reverse.map (q + ·) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [loopLog, List.filterMap_append, List.filterMap_append, List.filterMap_append,
        visitLog, List.filterMap_append, skip, ih, List.range_succ, List.reverse_append,
        List.reverse_singleton, List.map_append]
      rfl
  exact loop d le_rfl

theorem transpose_stores (p q : ℕ) (X : Split.IntTable m n) (t : Fin m → ℤ) :
    (transposeLog p q X t).filterMap DenomRAM.storeAddress =
      (List.range (n*m)).reverse.map (q + ·) ++ (List.range m).reverse.map (q+n*m + ·) := by
  rw [transposeLog, List.filterMap_append, List.filterMap_append, gather_stores, gather_stores]
  rfl

#print axioms transpose_observed
#print axioms transpose_stores
end CVPRelease.ColumnRAM
