import ExactCVP.ReleaseRelocForestLink

/-! # Boundary cases on the actual instruction lists -/

namespace CVPRelease.RelocForest.Tests

open LinftySVP.Algorithm (Program State)
open LinftySVP.Algorithm.Structured (fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib.Compose (Runs)
open ForestLoop (Kernel)
open GaussRAM (relocate)
open Guest (Placed)

def empty : Kernel := fun _ => []

theorem empty_relocatable : Relocatable empty := fun _ _ => rfl

/-- With no body, the taken target and the backedge coincide. -/
theorem zero_body (base pc : ℕ) :
    (ForestLoop.code empty pc).map (relocate base) =
      [.jmpPos 119 (base + pc + 2), .jmpPos 113 (base + pc + 3), .jmpPos 113 (base + pc)] := by
  rw [← loop_code empty_relocatable base pc]
  rfl

theorem zero_initialized {base pc : ℕ} {P : Program}
    (site : Placed P (base + pc) ((ForestLoop.program empty pc).map (relocate base))) :
    let p := base + pc
    P[p + 87]? = some (.jmpPos 119 (p + 89)) ∧
    P[p + 88]? = some (.jmpPos 113 (p + 90)) ∧
    P[p + 89]? = some (.jmpPos 113 (p + 87)) ∧
    p + (ForestLoop.program empty p).length = p + 90 := by
  intro p
  obtain ⟨_, test, leave, _, back, exit⟩ := program_fetch empty_relocatable site
  exact ⟨test, leave, back, exit⟩

/-- Even a zero-width text has a real library execution, on arbitrary
memory and at any PC, without a host-length premise. -/
theorem skip_runs (P : Program) (s : State) (W : Window) (live : s.halted = false) :
    DistinctRows.Placed W s.pc .skip P s s 0 0 ∅ ∧ Bill P s s 0 0 := by
  have cert := Runs.skip W s.mem ∅ (post := fun m => m = s.mem) rfl
  have place : Placed P (s.pc + 0)
      ((fragment ctl (lowered .skip) 0).map (relocate s.pc)) := by
    intro i hi
    exact (Nat.not_lt_zero i hi).elim
  obtain ⟨z, k, path, _, _, _, bill⟩ := installed_runs cert live rfl place
  obtain rfl : k = 0 := Nat.eq_zero_of_le_zero path.bound
  have state : s = z := (PMF.mem_support_pure_iff ..).mp
    (show s ∈ (PMF.pure z).support by
      rw [← path.path]
      exact (PMF.mem_support_pure_iff ..).mpr rfl)
  subst z
  exact ⟨path, bill⟩

/-- A forward jump to the return and an internal backward jump, with a
signed literal and a random-bit instruction between them. -/
def branching (pc : ℕ) : Program :=
  [.jmpPos 7 (pc + 4), .const 33 (-9), .randBit 8, .jmpPos 9 pc]

theorem branching_relocatable : Relocatable branching := by
  intro base pc
  simp only [branching, List.map_cons, List.map_nil, relocate, Nat.add_assoc]

/-- Both jumps within the body and the surrounding control instructions
move. The data operands are unchanged. -/
theorem double_move :
    ((ForestLoop.code branching 11).map (relocate 17)).map (relocate 37) =
      [.jmpPos 119 67, .jmpPos 113 72, .jmpPos 7 71, .const 33 (-9),
       .randBit 8, .jmpPos 9 67, .jmpPos 113 65] := by
  rw [← loop_code branching_relocatable 17 11, ← loop_code branching_relocatable 37 (17+11)]
  rfl

/-- A fixed jump to zero cannot be treated as a fall-through spill list. -/
theorem constant_jump_fails : ¬ Relocatable (fun _ => [.jmpPos 113 0]) := by
  intro h
  have bad : ([.jmpPos 113 0] : Program) = [.jmpPos 113 1] := h 1 0
  cases bad

/-- A stand-in for the unconstrained earlier list, with references to the
external boundary and the internal dispatch. -/
def prior : Program :=
  [.jmpPos 88 5013, .jmpPos 149 1353] ++ List.replicate 1080 (.const 14 (-3))

theorem prior_size : prior.length = 1082 := by
  rw [prior, List.length_append, List.length_replicate]
  rfl

theorem concrete_host (before rest : Program) :
    let p := before.length
    let host := before ++ ((origin prior).map (relocate p) ++ rest)
    host[p]? = some (.jmpPos 88 (p + 5013)) ∧
    host[p + 1]? = some (.jmpPos 149 (p + 1353)) ∧
    host[p + 1082]? = some (.const 20 0) ∧
    host[p + 1305]? = some (.const 20 0) ∧
    host[p + 1353]? = some (.jmpPos 150 (p + 2636)) ∧
    host[p + 2635]? = some (.jmpPos 113 (p + 4528)) ∧
    host[p + 4527]? = some (.jmpPos 113 (p + 2723)) ∧
    host[p + 4528]? = some (.const 20 8) ∧
    host[p + 5013]? = rest[0]? := by
  intro p host
  have all : Placed host p ((origin prior).map (relocate p)) := place_between before _ rest
  have loc := body_sites prior_size all
  obtain ⟨chart, publish, dispatch, _, _, finish⟩ := loc.entries
  obtain ⟨_, _, _, skip, _, _, back⟩ := loc.jumps
  exact ⟨loc.entry_op (i := .jmpPos 88 5013) rfl,
    fetch_op (j := 1) (i := .jmpPos 149 1353) loc.entry rfl,
    chart, publish, dispatch, skip, back, finish, host_boundary before rest prior_size 0⟩

theorem no_continuation (before : Program) :
    (before ++ (origin prior).map (relocate before.length))[before.length + 5013]? = none := by
  simpa only [List.append_nil, Nat.add_zero, List.getElem?_nil] using
    host_boundary before [] prior_size 0

theorem caller_halt (before : Program) :
    (before ++ ((origin prior).map (relocate before.length) ++ [.halt]))[
      before.length + 5013]? = some .halt :=
  host_boundary before [.halt] prior_size 0

/-- The original-rank branch has a longer fresh arm. Its skip and leave
target the caller, and its final word jumps back to the fresh guard. -/
theorem original_mode (before rest : Program) :
    let p := before.length
    let host := before ++ ((LayerTables.original 0).map (relocate p) ++ rest)
    host[p + 760]? = some (.jmpPos 150 (p + 2043)) ∧
    host[p + 2042]? = some (.jmpPos 113 (p + 4078)) ∧
    host[p + 2131]? = some (.jmpPos 113 (p + 4078)) ∧
    host[p + 4077]? = some (.jmpPos 113 (p + 2130)) ∧
    host[p + 4078]? = rest[0]? := by
  intro p host
  have all : Placed host p ((LayerTables.original 0).map (relocate p)) := place_between before _ rest
  obtain ⟨_, _, sw, _, _⟩ := original_sites all
  have last := fetch_boundary before ((LayerTables.original 0).map (relocate p)) rest 0
  rw [List.length_map, LayerTables.original_length] at last
  exact ⟨sw.dispatch, sw.skip, sw.freshExit, sw.freshBack, last⟩

#print axioms empty
#print axioms branching
#print axioms prior
#print axioms empty_relocatable
#print axioms branching_relocatable
#print axioms prior_size
#print axioms zero_body
#print axioms zero_initialized
#print axioms skip_runs
#print axioms double_move
#print axioms constant_jump_fails
#print axioms concrete_host
#print axioms no_continuation
#print axioms caller_halt
#print axioms original_mode

end CVPRelease.RelocForest.Tests
