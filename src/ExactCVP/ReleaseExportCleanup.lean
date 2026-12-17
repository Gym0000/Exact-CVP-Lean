import ExactCVP.ReleaseExportReturn

/-!
# Physical release immediately following the copy

The unconditional return of the exporter is the journal eraser's entry.
Register 224 survives cleanup, as does the entire output interval.
-/

namespace CVPRelease.Export

open Guest
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {P : Program} {s v t : State} {F out pc cap n : ℕ} {g : Memory} {xs : List ℕ}
  {reply : List Bool}

def fullCode (pc : ℕ) : Program := code pc ++ Clear.code (pc+20)

theorem fullCode_length (pc : ℕ) : (fullCode pc).length = 31 := rfl

theorem placed_fullCode (pre post : Program) :
    Placed (pre ++ fullCode pre.length ++ post) pre.length (fullCode pre.length) := by
  intro j hj
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

def fullWrites (F out cap : ℕ) (xs : List ℕ) : Finset ℕ :=
  writes out cap ∪ Clear.writes F xs.length (Clear.dest F xs)

def fullSteps (cap logLen : ℕ) (z : ℤ) : ℕ :=
  steps cap logLen z + Clear.steps logLen

def fullCost (F out pc cap : ℕ) (g : Memory) (xs : List ℕ) : ℕ :=
  bill F out pc cap xs.length g + Clear.bill F xs.length (pc+20) (Clear.dest F xs)

/-- Includes all log occurrences, also repeated and zero writes. -/
def fullBudget (F pc cap : ℕ) (g : Memory) (xs : List ℕ) : ℕ :=
  budget F pc cap xs.length g + Clear.budget F (pc+20) xs

theorem status_untouched (highBase : 257 ≤ F) (xs : List ℕ) :
    224 ∉ Clear.writes F xs.length (Clear.dest F xs) := by
  intro hit
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hit
  simp only [Clear.bodyWrites, Clear.dest, Finset.mem_insert, Finset.mem_singleton,
    data, slot] at hj
  omega

theorem result_preserved (r : Returned P F out pc cap g xs s v)
    (fr : Frame F v.mem t.mem)
    (same : SameOutside (Clear.writes F xs.length (Clear.dest F xs)) v.mem t.mem) :
    Result out cap xs.length g t.mem := by
  have hl := r.retained.low
  have room := r.retained.room
  have le := (copied_le cap xs.length (g 0)).trans (min_le_left ..)
  refine ⟨(same _ (status_untouched r.retained.base xs)).trans r.result.status,
    (fr out (by omega) (by omega)).trans r.result.header, ?_⟩
  intro i hi
  exact (fr _ (by omega) (by omega)).trans (r.result.payload i hi)

/-- The midpoint exhibits the unmodified image and the suffix erases it. -/
structure Released (P : Program) (F out pc cap : ℕ) (g : Memory) (xs : List ℕ)
    (s t : State) : Prop where
  path : Clear.Path P s t (fullSteps cap xs.length (g 0)) (fullCost F out pc cap g xs)
    (fullWrites F out cap xs)
  stop : t.pc = pc + (fullCode pc).length
  midpoint : ∃ v, Returned P F out pc cap g xs s v ∧
    run P (Clear.steps xs.length) v = PMF.pure t ∧ t.mem = Clear.erase F xs.length v.mem
  result : Result out cap xs.length g t.mem
  regs : Guest.Regs F 0 t.mem
  clean : Clean F t.mem
  frame : OutputFrame F out cap s.mem t.mem
  fuel : fullSteps cap xs.length (g 0) ≤ fullBudget F pc cap g xs
  time : t.time ≤ s.time + fullBudget F pc cap g xs

theorem Returned.clear (r : Returned P F out pc cap g xs s v)
    (pl : Placed P (pc+20) (Clear.code (pc+20))) :
    ∃ t, Released P F out pc cap g xs s t := by
  obtain ⟨t, run, live, stop, mem, frame, regs, clean, pre, same, clock, fuel, cost⟩ :=
    Clear.run_clear r.retained.base r.path.live (show v.pc = pc+20 from r.stop)
      pl r.retained.regs r.retained.image
  have tail : Clear.Path P v t (Clear.steps xs.length)
      (Clear.bill F xs.length (pc+20) (Clear.dest F xs))
      (Clear.writes F xs.length (Clear.dest F xs)) := ⟨run, live, clock, pre⟩
  have sub := writes_mono (out := out) ((copied_le cap xs.length (g 0)).trans (min_le_left ..))
  refine ⟨t, (r.path.toPath.enlarge (sub.trans Finset.subset_union_left)).join
    (tail.enlarge Finset.subset_union_right), stop, ⟨v, r, run, mem⟩, result_preserved r frame same,
    regs, clean, ?_, Nat.add_le_add r.fuel fuel, ?_⟩
  · intro a ha own away
    exact (frame a ha own).trans (r.frame a ha own away)
  · rw [fullBudget, ← Nat.add_assoc]
    exact cost.trans (Nat.add_le_add_right r.time _)

/-- Execute both placed programs, leaving a clean guest bank and a live PC. -/
theorem run_export_clear (live : s.halted = false) (start : s.pc = pc)
    (pl : Placed P pc (fullCode pc)) (regs : Guest.Regs F xs.length s.mem)
    (im : Image F g xs s.mem) (dst : s.mem 216 = (out : ℤ))
    (limit : s.mem 217 = (cap : ℤ)) (low : 257 ≤ out) (room : out+1+cap ≤ F) :
    ∃ t, Released P F out pc cap g xs s t := by
  unfold fullCode at pl
  obtain ⟨v, r⟩ := run_export live start (Address.placed_left pl) regs im dst limit low room
  exact r.clear (Address.placed_right pl)

theorem Released.stores (r : Released P F out pc cap g xs s t)
    (stored : Spec.Stores g reply) (fits : reply.length ≤ cap) :
    t.mem 224 = 1 ∧ Spec.Stores (view out t.mem) reply := by
  obtain ⟨_, mid, _, _⟩ := r.midpoint
  exact r.result.stores mid.retained.image stored fits

theorem Released.peak (r : Released P F out pc cap g xs s t) (well : WellFormed s) :
    t.peak ≤ s.peak + 2 * fullBudget F pc cap g xs := by
  have h := peak_le_initial_plus_twice_elapsed P _ s t well (by
    rw [r.path.run_eq, PMF.mem_support_pure_iff])
  have := r.time
  omega

end CVPRelease.Export
