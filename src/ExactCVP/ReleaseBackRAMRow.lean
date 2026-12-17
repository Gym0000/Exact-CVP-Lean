import ExactCVP.ReleaseBackRAMClear
import ExactCVP.ReleaseBackRAMValue

/-! # One physical reverse update and its relation to the final solution -/

namespace CVPRelease.BackRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table Vec Small)
open Edge (Fits RowAt Log)
open ScoreRAM (Traced)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits

variable {W : Window} {s y : Mem} {p : Ports} {n k w : ℕ}
  {A : Table n} {b o v : Vec n}

def rowLog (p : Ports) (A : Table n) (b o v : Vec n) (i : Fin n) (a : ℤ) : Log :=
  [none, none, none] ++ (valueLog p A b o v i ++ putLog p i a)

theorem rowLog_length (p : Ports) (A : Table n) (b o v : Vec n) (i : Fin n) (a : ℤ) :
    (rowLog p A b o v i a).length = rowTicks n := by
  simp only [rowLog, List.length_append, valueLog_length]
  rfl

/-- One physical predecrement, dot, round and write. This works for any
resident v with the current growth bound. Only one high cell may change. -/
theorem row_exact (i : Fin n) (l : Layout W p n) (h : Input p k A b o s)
    (live : Live p n (i.val+1) s) (cells : RowAt s p.out v)
    (small : Small w A b o) (fit : Fits (capacity n w (i.val+1)) v)
    (wide : width n w p.stride ≤ (W.env 0).width) :
    ∃ y, Traced W rowBody s y (rowTicks n) (insert (p.out+i.val) scratch)
        (rowLog p A b o v i (Backsolve.term A b o i v)) ∧
      Live p n i.val y ∧ RowAt y p.out (Backsolve.write A b o i v) := by
  obtain ⟨a, addr, next, ptr⟩ := address_exact i l h.args live
  have ha := h.keep l (addr.frame.mono scratch_sub)
  have va := row_keep cells l addr.frame
  obtain ⟨u, calcPath, acc⟩ := value_exact i l ha next ptr va small fit wide
  have vu := row_keep va l (calcPath.frame.mono edge_sub)
  have size := (Backsolve.invariant small i fit).2.result.trans
    ((width_bounds n w p.stride).2.1.trans wide)
  obtain ⟨y, put, done, word, _⟩ := put_exact i l (next.keep calcPath.frame) acc size
  have sub : scratch ⊆ insert (p.out+i.val) scratch := Finset.subset_insert ..
  have subPut : ({29,p.out+i.val} : Finset ℕ) ⊆ insert (p.out+i.val) scratch :=
    Finset.insert_subset (sub (by decide)) (Finset.singleton_subset_iff.mpr
      (Finset.mem_insert_self ..))
  refine ⟨y, (addr.enlarge sub).seq ((calcPath.enlarge (edge_sub.trans sub)).seq
    (put.enlarge subPut)), done, ?_⟩
  intro j
  by_cases eq : j = i
  · subst j
    simpa [Backsolve.write] using word
  · rw [Backsolve.write, ite_eq_right eq]
    exact (put_other l put.frame eq).trans (vu j)

/-- At a loop test with count j, the low j cells are still zero. The
higher cells already have their final values, including the unused suffix. -/
def current (answer : Vec n) (j : ℕ) : Vec n :=
  fun i => if j ≤ i.val then answer i else 0

theorem current_start (A : Table n) (b o : Vec n) (k : ℕ) :
    current (Backsolve.solve A b o k) k = fun _ => 0 := by
  funext i
  rw [current]
  split
  · rename_i hi
    exact Backsolve.fixed A b o (fun _ => 0) i hi
  · rfl

theorem current_end (v : Vec n) : current v 0 = v := by
  funext i
  simp [current]

/-- The remaining recursion certifies that this store is final for i.
No triangularity or diagonal sign hypothesis enters the argument. -/
theorem current_step (i : Fin n)
    (rest : Backsolve.loop A b o (i.val+1) (current v (i.val+1)) = v) :
    Backsolve.term A b o i (current v (i.val+1)) = v i ∧
    Backsolve.write A b o i (current v (i.val+1)) = current v i.val ∧
    Backsolve.loop A b o i.val (current v i.val) = v := by
  rw [Backsolve.loop_step _ _ _ i.isLt] at rest
  have val := congrFun rest i
  rw [Backsolve.fixed _ _ _ _ _ le_rfl, Backsolve.write, ite_eq_left rfl] at val
  have eq : Backsolve.write A b o i (current v (i.val+1)) = current v i.val := by
    funext j
    rw [Backsolve.write, val]
    by_cases e : j = i
    · subst j
      simp [current]
    · have ne : j.val ≠ i.val := mt Fin.ext e
      have iff : i.val+1 ≤ j.val ↔ i.val ≤ j.val := by omega
      simp only [ite_eq_right e, current, iff]
  rw [eq] at rest
  exact ⟨val, eq, rest⟩

#print axioms row_exact
#print axioms current_step

end CVPRelease.BackRAM
