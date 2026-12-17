import ExactCVP.ReleaseHotSetupRead

/-! # Deriving the four ports from the actual trial controller -/
namespace CVPRelease.HotSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open ActualTags (queries bitLift)
open TapeRAM (Tape image)
open Edge (ExactRun)

open Spec (Coeff)
open Greedy (replay Tapes)
open CVP.Parameters (Schedule)
open FlagLayout (Bases)
open CanonRows (nextFree)
open CanonGate (start)
open GramRebase (stageWidth)

variable {m n p F f b : ℕ} {A B : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {a : Bases} {s z : State} {sch : Schedule}
    {w : Tape n} {c : Bool}

/-- The canonical movement base is a function of the wire layout. No caller
has to supply this pointer or bound the old contents of 224 to execute setup. -/
structure Rows (p F m : ℕ) (us : List (Coeff n)) (s : Memory) : Prop where
  high : 258 ≤ nextFree p m n
  room : nextFree p m n + us.length*n ≤ F
  base : s 224 = (nextFree p m n : ℤ)
  count : s 105 = (us.length : ℤ)
  data : Edge.TableAt s (nextFree p m n) us.get

theorem Rows.hot (r : Rows p F m us s.mem) : GridArgs.hotRows n s.mem = us := by
  rw [GridArgs.hotRows, r.base, r.count, Int.toNat_natCast, Int.toNat_natCast]
  exact RunArgs.read_eq rfl r.data

theorem Rows.keep (r : Rows p F m us s.mem) (ret : Returned c s p F b B t w z) :
    Rows p (cursor c F m n) m us z.mem := by
  have le := (order F m n).1.trans ((order F m n).2.1.trans (cursor_bounds c F m n).1)
  exact ⟨r.high, r.room.trans le, ret.result.movement,
    (ret.kept.bank 105 (by decide) (by decide)).trans r.count,
    FlagBank.table r.data r.high r.room (fun i l h => ret.kept.old i (by omega) h)⟩

theorem grid_high (r : GridInput.Input sch A t x us a f s) : 265 ≤ start A x a := by
  have lg := CVPRelease.Input.fields_count_le A t
  have src := r.layout.consumed
  unfold SafeStart.free SafeStart.F₀ SafeStart.a at src
  unfold CVPRelease.Input.fieldCount at lg
  have := r.layout.matrix
  have := r.layout.transformation
  have rows := BasisGrid.rowBase_eq a m n
  have e := BasisGrid.rows_end a m n
  have u := BasisGrid.unit_start a m n
  have v := BasisGrid.unit_end a m n
  rw [start, BasisGrid.frontier, BasisGrid.gridBase_eq]
  omega

theorem grid (r : GridInput.Input sch A t x us a f s) :
    Entry (start A x a) f (replay A x n).basis t s.mem ∧
    Rows (start A x a) f m us s.mem := by
  have high := grid_high r
  have space := r.room
  unfold CountGate.output at space
  have row : 258 ≤ nextFree (start A x a) m n := by rw [CanonRows.next_eq]; omega
  refine ⟨⟨⟨r.fields, r.head.rank, r.head.rows, r.p⟩, high, ?_, r.currentWire, r.clean⟩,
    row, space, r.movePtr, r.moveCount, r.moves⟩
  rw [CanonRows.next_eq, CanonRows.extra] at space
  rw [Nat.mul_succ, Nat.mul_assoc]
  omega

/-- Neither the intermediate shared Gram computation nor the two position
scans destroy the original table and its movement rows. -/
theorem controller (r : Positions.Ready sch A t x us z) :
    ∃ p F, Entry p F (replay A x n).basis t z.mem ∧ Rows p F m us z.mem ∧
      F.size ≤ FilterPrice.pointers sch n (cvpBits A t).length := by
  obtain ⟨v,d,ready,prev,pass⟩ := r.previous
  obtain ⟨a,f,s,u,input,step,phys⟩ := ready.previous
  let p := start A x a
  let F := GridSwitch.next (replay A x n).basis sch d
  have old : f ≤ d := by
    have eq := (phys.frame 212 (by decide)).trans step.pointer
    rw [prev, Int.natCast_inj] at eq
    rw [eq, RawCache.dest, RawCache.base]
    omega
  have le : f ≤ F := old.trans (GridSwitch.nextBound _ _ _).1
  have endp : z.mem 212 = (F : ℤ) := pass.cursor
  have tail := r.clean
  have size := r.bound
  rw [endp, Int.toNat_natCast] at tail size
  have saved (i : ℕ) (hi : i = 105 ∨ i = 224 ∨ 239 ≤ i ∧ i ≤ 241) : z.mem i = s.mem i := by
    have a₁ : z.mem i = v.mem i := pass.stable _ (by omega)
    have a₂ : v.mem i = u.mem i := phys.frame _ (by rw [GridArgs.mem_writes]; omega)
    exact a₁.trans (a₂.trans (step.saved _ (by unfold MoveBank.tracked; omega)))
  have carry : FlagBank.Before f s.mem z.mem := fun i lo hi =>
    (pass.stable _ (by omega)).trans ((phys.unchanged _ (by omega)).trans (step.old _ lo hi))
  obtain ⟨entry, rows⟩ := grid input
  have room := rows.room
  rw [CanonRows.next_eq, CanonRows.extra] at room
  refine ⟨p,F,⟨⟨(saved _ (by decide)).trans entry.base, (saved _ (by decide)).trans entry.cols,
    (saved _ (by decide)).trans entry.rows, endp⟩, entry.high, entry.room.trans le, ?_, tail⟩,
    ⟨rows.high, rows.room.trans le, (saved _ (by decide)).trans rows.base,
      (saved _ (by decide)).trans rows.count, FlagBank.table rows.data rows.high rows.room carry⟩, size⟩
  intro i
  have hi := i.isLt.trans_eq (CVPRelease.Input.fields_length _ _)
  unfold CVPRelease.Input.fieldCount at hi
  have hp := entry.high
  exact (carry (p+i.val) (by unfold p; omega) (by unfold p; omega)).trans (entry.wire i)

/-- The width for the current basis is polynomial in the original input length
even on a replay which never found an optimal flag. -/
theorem replay_widths (full : LinearIndependent ℚ A.col) (t : Fin m → ℚ) (x : Tapes n) :
    WarmTargets.Widths (stageWidth (cvpBits A t).length) (replay A x n).basis t := by
  have den := (CacheRAM.wire_den A t).2
  have den' : bits (Twice.inputDen A t : ℤ) ≤ stageWidth (cvpBits A t).length :=
    den.trans (Nat.le_add_left ..)
  have h := CanonRows.field_bound (GramRebase.at_stage t x full n)
    (GramRebase.stage_small t x full n) den'
  obtain ⟨hg, ht⟩ := max_le_iff.mp h
  refine ⟨fun i j => ?_, CanonRows.vector_width.mp ht⟩
  exact ⟨(Grid.entry_bounds _ i j).1.trans hg, (Grid.entry_bounds _ i j).2.trans hg⟩

#print axioms grid
#print axioms controller
#print axioms replay_widths
#print axioms Rows.keep
end CVPRelease.HotSetup
