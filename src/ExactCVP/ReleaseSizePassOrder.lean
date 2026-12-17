import ExactCVP.ReleaseSizePassPlaced

/-! # Every physical output store, in order, at any placement -/

namespace CVPRelease.SizePass

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table correction change)
open Edge (ExactRun Observed Log TableAt RowAt FitsTable loopLog)
open ScoreRAM (Traced)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, State → MachineState,
  Program → Code, run → execute

variable {W : Window} {s y : Mem} {n w a d k : ℕ} {C : Table n}

/-- Keep the stores below the work row. There are no indirect writes
below d in this program. -/
def outputs (d n : ℕ) (l : Log) :=
  (ScoreRAM.stores l).filter (fun e => decide (e.1 < d+n*n))

theorem outputs_append (d n : ℕ) (l r : Log) :
    outputs d n (l++r) = outputs d n l ++ outputs d n r := by
  rw [outputs, ScoreRAM.stores_append, List.filter_append]
  rfl

theorem call_order (a d : ℕ) (C : Table n) (j : Fin n) :
    ScoreRAM.stores (callLog a d C j) =
      List.ofFn (fun r : Fin n => (d+n*n+r.rev.val, (0 : ℤ))) ++
      List.ofFn (fun r : Fin j.val => (d+n*n+r.rev.val,
        correction C j (r.rev.castLE j.isLt.le))) :=
  BackRAM.back_order ..

theorem call_outputs (a d : ℕ) (C : Table n) (j : Fin n) :
    outputs d n (callLog a d C j) = [] := by
  rw [outputs, call_order]
  apply List.filter_eq_nil_iff.mpr
  intro e he
  rcases List.mem_append.mp he with h | h <;> obtain ⟨r, rfl⟩ := List.mem_ofFn.mp h <;>
    simp

def columnStores (d : ℕ) (C : Table n) (j : Fin n) :=
  List.ofFn (fun r : Fin n => (d+r.rev.val*n+j.val, Backsolve.change C r.rev j))

theorem column_outputs (a d : ℕ) (C : Table n) (j : Fin n) :
    outputs d n (columnLog a d C j) = columnStores d C j := by
  rw [columnLog, outputs_append, outputs_append, outputs_append, call_outputs,
    show outputs d n [none,none] = [] from rfl, show outputs d n [none] = [] from rfl,
    List.append_nil, List.append_nil, List.nil_append, outputs, scatter_order]
  apply List.filter_eq_self.mpr
  intro e he
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp he
  have := Edge.flat_bound r.rev j
  exact decide_eq_true (show d+r.rev.val*n+j.val < d+n*n by omega)

theorem loop_outputs (a d : ℕ) (C : Table n) (hk : k ≤ n) :
    outputs d n (loopLog (fun r => columnLog a d C r.rev) k hk) =
      (List.ofFn (fun r : Fin k => columnStores d C (r.rev.castLE hk).rev)).flatten := by
  induction k with
  | zero => simp [loopLog]; rfl
  | succ k ih =>
    rw [loopLog, outputs_append, outputs_append, outputs_append, column_outputs, ih,
      show outputs d n [none] = [] from rfl, show outputs d n [none,none] = [] from rfl,
      List.nil_append, List.nil_append, List.ofFn_succ, List.flatten_cons]
    congr 1
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext r
    apply congrArg (columnStores d C)
    apply congrArg Fin.rev
    apply Fin.ext
    simp [Fin.rev]

/-- Columns ascend, rows descend. The physical array itself is row-major. -/
theorem pass_order (a d : ℕ) (C : Table n) :
    outputs d n (passLog a d C) = (List.ofFn (columnStores d C)).flatten := by
  rw [passLog, outputs_append, loop_outputs, show outputs d n initLog = [] from rfl,
    List.nil_append]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  exact congrArg (columnStores d C) (Fin.rev_rev j)

theorem output_mem (a d : ℕ) (C : Table n) (i j : Fin n) :
    some (.write (d+i.val*n+j.val) (Backsolve.change C i j)) ∈ passLog a d C := by
  have out : (d+i.val*n+j.val, Backsolve.change C i j) ∈ outputs d n (passLog a d C) := by
    rw [pass_order]
    apply List.mem_flatten.mpr
    refine ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, ?_⟩
    exact List.mem_ofFn.mpr ⟨i.rev, by simp⟩
  obtain ⟨e, he, h⟩ := List.mem_filterMap.mp (List.mem_filter.mp out).1
  cases e with
  | none => contradiction
  | some e =>
    cases e with
    | read => contradiction
    | write p v =>
      change some (p,v) = some _ at h
      cases h
      exact he

theorem column_length (a d : ℕ) (C : Table n) (j : Fin n) :
    (columnLog a d C j).length = columnTicks n j.val := by
  rw [columnLog, List.length_append, List.length_append, List.length_append, callLog,
    BackRAM.backLog_length, scatterLog, List.length_append, Edge.loopLog_length
      (ticks := 11) (fun _ => rfl)]
  rfl

theorem loop_length (a d : ℕ) (C : Table n) (hk : k ≤ n) :
    (loopLog (fun r => columnLog a d C r.rev) k hk).length = loopTicks n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [loopLog, List.length_append, List.length_append, List.length_append, column_length,
      ih, loopTicks, show (⟨k,hk⟩ : Fin n).rev.val = n-(k+1) by simp [Fin.rev]]
    simp only [List.length_cons, List.length_nil]
    omega

theorem pass_length (a d : ℕ) (C : Table n) :
    (passLog a d C).length = passTicks n := by
  rw [passLog, List.length_append, loop_length]
  rfl

/-- A fetched indirect store witnesses each cell, including diagonal and
zero cells that might already contain the prescribed value. -/
theorem stores_at {P : Code} {x : MachineState} (trace : Chunks.Follows P x (passLog a d C))
    (i j : Fin n) :
    ∃ t < passTicks n, ∀ u ∈ (execute P t x).support,
      Chunks.indirect u.mem P[u.pc]? =
        some (.write (d+i.val*n+j.val) (Backsolve.change C i j)) := by
  obtain ⟨t, ht, slot⟩ := List.mem_iff_getElem.mp (output_mem a d C i j)
  exact ⟨t, ht.trans_eq (pass_length ..), fun u hu => (trace t ht u hu).trans slot⟩

#print axioms pass_order
#print axioms pass_length
#print axioms stores_at

end CVPRelease.SizePass
