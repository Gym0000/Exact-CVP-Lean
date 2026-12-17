import ExactCVP.ReleaseShortestRAMResult

/-! Count and order the actual high stores and the subsequent cached reads.
The first loop has no loads, and the final scan performs no stores. -/

namespace CVPRelease.ShortestRAM

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Split (IntTable)
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log loopLog)
open ScoreRAM

open SVPBoost (Tape)
open Chunks (Access indirect)

variable {m n u : ℕ}

def readOf : Option Access → Option (ℕ × ℤ)
  | some (.read a v) => some (a,v)
  | _ => none

def reads (l : Log) := l.filterMap readOf

theorem reads_append (l r : Log) : reads (l ++ r) = reads l ++ reads r :=
  List.filterMap_append

/-- The physical loop runs a countdown, with successive values of its
indirect operand at increasing table addresses. -/
theorem loop_reads {f : Fin u → Log} (a : Fin u → ℕ × ℤ)
    (h : ∀ i, reads (f i) = [a i]) (k : ℕ) (hk : k ≤ u) :
    reads (loopLog f k hk) = List.ofFn (fun i : Fin k => a (i.rev.castLE hk)) := by
  induction k with
  | zero => simp [loopLog, reads, readOf]
  | succ k ih =>
    rw [loopLog, reads_append, reads_append, reads_append, h, ih, List.ofFn_succ]
    change a ⟨k,hk⟩ :: List.ofFn _ = _ :: _
    congr 1
    apply congrArg List.ofFn
    funext i
    apply congrArg a
    apply Fin.ext
    simp [Fin.rev]

theorem scan_reads (out : ℕ) (hu : 0 < u) (f : Fin u → ℤ) :
    reads (scanLog out hu f) = List.ofFn (fun i : Fin u => (out+i.val, f i)) := by
  cases u with
  | zero => omega
  | succ t =>
    rw [scanLog, reads_append, loop_reads (fun k : Fin (t+1-1) =>
      (out+(nextID k).val, f (nextID k))) (fun _ => rfl)]
    conv_rhs => rw [List.ofFn_succ]
    change (out, f ⟨0,hu⟩) :: List.ofFn _ = _ :: _
    congr 1
    apply congrArg List.ofFn
    funext i
    have eq : nextID (i.rev.castLE (le_refl t)) = i.succ := by
      apply Fin.ext
      simp [nextID,Fin.rev]
      omega
    rw [eq]

theorem scan_no_stores (out : ℕ) (hu : 0 < u) (f : Fin u → ℤ) :
    stores (scanLog out hu f) = [] := by
  rw [scanLog, stores_append, no_loop_stores (fun _ => rfl)]
  rfl

theorem units_no_reads (a n : ℕ) : reads (unitsLog a n) = [] := by
  have none (k : ℕ) (hk : k ≤ n*n) :
      reads (loopLog (fun j : Fin (n*n) => unitCellLog a n j.rev.val) k hk) = [] := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [loopLog, reads_append, reads_append, reads_append, ih]
      rfl
  rw [unitsLog, reads_append, none]
  rfl

theorem store_order (p q a out : ℕ) (X : IntTable m n) (pos : 0 < n) (xs : Tape n) :
    stores (accessLog p q a out X pos xs) =
      List.ofFn (fun t : Fin (n*n) => (a+t.val, indicator n t.val)) ++
      List.ofFn (fun i : Fin (n+xs.length) => (out+i.val, scores X 0 (rows xs) i)) := by
  rw [accessLog, stores_append, stores_append, stores_append, units_order, table_order, scan_no_stores]
  exact List.append_nil _

theorem read_order (p q a out : ℕ) (X : IntTable m n) (pos : 0 < n) (xs : Tape n) :
    reads (accessLog p q a out X pos xs) =
      reads (tableLog p q a out X 0 (rows xs)) ++
      List.ofFn (fun i : Fin (n+xs.length) => (out+i.val, scores X 0 (rows xs) i)) := by
  rw [accessLog, reads_append, reads_append, reads_append, units_no_reads, scan_reads,
    List.nil_append, show reads [none,none,none] = [] from rfl, List.append_nil]

/-- Zero-based tick of the identity store for flat address a+t. -/
def unitTick (t : ℕ) := 5 + (t*(7+3)+1+6)

theorem unit_slot (a : ℕ) (i : Fin (n*n)) :
    (unitsLog a n)[unitTick i.val]? = some (some (.write (a+i.val) (indicator n i.val))) := by
  rw [unitsLog, unitTick, List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
  have h := loop_tick (f := fun j : Fin (n*n) => unitCellLog a n j.rev.val)
    (c := 7) (a := 6) (fun _ => rfl) (by decide) (n*n) le_rfl i
  rw [h, show (i.rev.castLE (le_refl (n*n))).rev = i from Fin.rev_rev i]
  rfl

theorem units_length (a n : ℕ) : (unitsLog a n).length = unitsTicks n := by
  rw [unitsLog, List.length_append, Edge.loopLog_length (ticks := 7) (fun _ => rfl)]
  rfl

theorem table_length (p q a out : ℕ) (X : IntTable m n) (xs : Tape n) :
    (tableLog p q a out X 0 (rows xs)).length = tableTicks (n+xs.length) m n := by
  rw [tableLog, List.length_append, Edge.loopLog_length (fun _ => cellLog_length ..)]
  rfl

theorem access_unit (p q a out : ℕ) (X : IntTable m n) (pos : 0 < n) (xs : Tape n)
    (i j : Fin n) :
    (accessLog p q a out X pos xs)[unitTick (i.val*n+j.val)]? =
      some (some (.write (a+i.val*n+j.val) (SVPBoost.unit i j))) := by
  have small : unitTick (i.val*n+j.val) < (unitsLog a n).length := by
    rw [units_length]
    unfold unitTick unitsTicks
    have := Edge.flat_bound i j
    omega
  rw [accessLog, List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_left small, Nat.add_assoc, ← indicator_cell]
  exact unit_slot a ⟨_,Edge.flat_bound i j⟩

theorem access_score (p q a out : ℕ) (X : IntTable m n) (pos : 0 < n) (xs : Tape n)
    (i : Fin (n+xs.length)) :
    (accessLog p q a out X pos xs)[unitsTicks n + storeTick m n i.val]? =
      some (some (.write (out+i.val) (scores X 0 (rows xs) i))) := by
  have small := storeTick_lt m n i
  rw [accessLog, List.getElem?_append_left (by rw [List.length_append, units_length, table_length]; omega), List.getElem?_append_right (by rw [units_length]; omega),
    units_length, Nat.add_sub_cancel_left, tableLog_slot]

#print axioms store_order
#print axioms read_order
#print axioms access_unit
#print axioms access_score

end CVPRelease.ShortestRAM
