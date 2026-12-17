import ExactCVP.ReleaseOtherRowsScan

/-! # Exact execution, the ordered opcode schedule and the caller frame -/

namespace CVPRelease.OtherRows

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (slot_mem row_sub)

open Edge (Observed Log loopLog loopLog_length)

variable {W : Window} {b : Bases} {s z : Memory} {v m n w : ℕ}
  {C : Twice.Cleared m n} {Y : IntTable v n} {h : Fin n → ℤ}

/-- One entry per instruction, observed at the current PC and memory.
The outer countdown is reversed once by stepLog to visit 0 through v-1. -/
def schedule (b : Bases) (C : Twice.Cleared m n) (Y : IntTable v n) (h : Fin n → ℤ) : Log :=
  [none, none, none, none] ++ loopLog (stepLog b C Y h) v le_rfl

theorem schedule_length (b : Bases) (C : Twice.Cleared m n) (Y : IntTable v n) (h : Fin n → ℤ) :
    (schedule b C Y h).length = ticks v m n := by
  rw [schedule, List.length_append, loopLog_length (step_length b C Y h)]
  rfl

theorem rows_exact (l : Layout W b v m n) (d : Entry b C Y h s) (a : Bounds w C Y h)
    (wide : 3*(w+2) ≤ W.width) :
    ∃ z, ExactRun W rowsText s z (ticks v m n) (writes b v m n) ∧
      Result b C Y h z ∧ Observed rowsText s (schedule b C Y h) := by
  obtain ⟨t, init, regs, cnt⟩ := setup_exact l d.args
  have start := init.enlarge (low_sub (by decide) b v m n)
  have base : Filling b C Y h v t :=
    ⟨d.keep l start.frame, regs, cnt, fun _ hi => by omega⟩
  have step (k : ℕ) (u : Memory) (hk : k < v) (f : Filling b C Y h (k+1) u) :=
    (f.round ⟨k,hk⟩ l a wide).1
  have ctrl : ctl ∈ writes b v m n := Finset.mem_union_left _ (by decide : ctl ∈ scratch)
  obtain ⟨z, loop, done, _⟩ := ExactRun.countdown (r := 232) (I := Filling b C Y h)
    l.work.room ctrl l.count (fun _ _ f => f.left) (fun _ _ f => f.stable l) step base
  have first : Observed (block setup) s [none,none,none,none] :=
    Observed.ops _ (by simp [setup, Named.Op.lower]) rfl
  exact ⟨z, start.seq loop, ⟨done.input, fun i => done.done i i.isLt⟩,
    first.seq start rfl (Observed.countdown (reg := 232) (I := Filling b C Y h)
      (step_length b C Y h) (fun _ _ f => f.left) (fun _ _ f => f.stable l)
      step (fun i _ f => (f.round i l a wide).2) base)⟩

/-- Every high address outside the work vector and result is protected,
even outside the window. Cells 240 through 255 are also protected. -/
structure Preserved (b : Bases) (v m n : ℕ) (s z : Memory) : Prop where
  reserved : ∀ j, 240 ≤ j → j ≤ 255 → z j = s j
  high : ∀ j, 256 < j → j ∉ rg b.work n → j ∉ rg b.out (v*m) → z j = s j

theorem preserved (l : Layout W b v m n) (fr : SameOutside (writes b v m n) s z) :
    Preserved b v m n s z := by
  constructor
  · intro j lo hi
    exact fr _ (l.fixed (by omega) (by rw [mem_scratch]; omega))
  · intro j hi work out
    apply fr
    intro e
    rcases Finset.mem_union.mp e with e | e
    · rw [mem_scratch] at e
      omega
    · exact (Finset.mem_union.mp e).elim work out

/-- The universal frame can carry a previously populated signed table
at every prefix, regardless of its width or cardinality. -/
theorem Preserved.table {p r d : ℕ} {X : IntTable r d} (f : Preserved b v m n s z)
    (hi : 256 < p) (free : Disjoint (rg p (r*d)) (payload b v m n)) (data : TableAt s p X) :
    TableAt z p X := by
  intro i j
  have away := Finset.disjoint_left.mp free (row_sub p d i (slot_mem _ j))
  exact (f.high _ (by omega) (fun e => away (Finset.mem_union_left _ e))
    (fun e => away (Finset.mem_union_right _ e))).trans (data i j)

theorem rows_run (l : Layout W b v m n) (d : Entry b C Y h s) (a : Bounds w C Y h)
    (wide : 3*(w+2) ≤ W.width) :
    Runs W rowsText s (ticks v m n) (writes b v m n) (fun z =>
      Result b C Y h z ∧ SameOutside (writes b v m n) s z ∧ Preserved b v m n s z) ∧
    PrefixIn rowsText s (ticks v m n) (writes b v m n) ∧
    Observed rowsText s (schedule b C Y h) := by
  obtain ⟨_, path, res, obs⟩ := rows_exact l d a wide
  exact ⟨path.runs ⟨res, path.frame, preserved l path.frame⟩, path.writes, obs⟩

#print axioms schedule_length
#print axioms rows_exact
#print axioms rows_run
#print axioms Preserved.table

end CVPRelease.OtherRows
