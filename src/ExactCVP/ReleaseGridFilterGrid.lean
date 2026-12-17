import ExactCVP.ReleaseGridFilterHandoff

/-! # The exact GridRAM size and width bounds in the filter -/

namespace CVPRelease.GridFilter

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run run_add instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized)
open Spec (Basis)
open LevelReuse (Cache)
open Grid (Width)
open GridRAM (pack PairAt pairValue)
open ExpLoop (Exact)
open CVPBase (gsLengthSq)

variable {m n a p b d k j r : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {q : Width} {qs : List Width} {u v : Memory}
  {C : Cache n} {W : Window} {s z : State} {P : Program}

def gridFields (C : Cache n) (A : Basis m n) :=
  max (AdjCheck.cacheBits C) (max (bits C.denominator)
    (2 * Grid.storedBits n (Grid.matrixHeight m n (Grid.entryBits A))))

theorem fields_le {H : ℕ} (h : ∀ q ∈ qs, WindowStep.inputBits C (fraction q) ≤ H) :
    fields C qs ≤ H := by
  induction qs with
  | nil => exact Nat.zero_le _
  | cons q qs ih =>
    exact max_le (h q List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem grid_fields_le (A : Basis m n) (C : Cache n) :
    fields C (GridRAM.output A) ≤ gridFields C A := by
  apply fields_le
  intro q h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  have lt := Nat.le_of_lt_succ (hi.trans_eq (GridRAM.output_length A))
  rw [GridRAM.output_at A hi]
  apply max_le_max le_rfl
  apply max_le_max le_rfl
  obtain ⟨x,y⟩ := GridRAM.term_bits lt
  exact max_le x y

def gridFee (a b d L : ℕ) (C : Cache n) (A : Basis m n) :=
  ReverseRAM.charge (addresses a b d n L)
    (WindowStep.dataBudget (gridFields C A) (ScalarBounds.bits n))
    (6 + ticks n (GridRAM.count m n (Grid.entryBits A)))

theorem grid_cost {E : Finset ℕ} {L : ℕ} (l : Layout a p b n (GridRAM.output A).length)
    (h : Metered (window a b d C (GridRAM.output A)) fromGrid E P s z
      (6+fuel A d (GridRAM.output A)) L) :
    z.time ≤ s.time + gridFee a b d L C A := by
  apply h.span.time.trans
  apply Nat.add_le_add_left
  change ReverseRAM.charge (addressBits (max (window a b d C (GridRAM.output A)).hi L))
    (WindowStep.dataBudget (fields C (GridRAM.output A)) (ScalarBounds.bits n)) _ ≤ _
  have bound := address_le l C d L
  have len := fuel_le A d (GridRAM.output A)
  rw [GridRAM.output_length] at len
  have wide : WindowStep.dataBudget (fields C (GridRAM.output A)) (ScalarBounds.bits n) ≤
      WindowStep.dataBudget (gridFields C A) (ScalarBounds.bits n) := by
    have := grid_fields_le A C
    unfold WindowStep.dataBudget WindowStep.width
    omega
  unfold gridFee ReverseRAM.charge
  apply Nat.mul_le_mul _ (Nat.add_le_add_left len 6)
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 bound) _)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add wide bound) _) 2)

/-- From an actual generator result there is no need to reinstall any
grid pointer or count. The adapter and every call are metered together. -/
theorem from_grid (rep : GramRebase.Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (hn : 0 < n) (h : Generated a (cache D X y) A r p d s.mem)
    (live : s.halted = false) (here : At P s.pc (gridProgram s.pc)) :
    let qs := GridRAM.output A
    let b := gridEnd A p
    let C := cache D X y
    let L := s.pc+164
    ∃ start z, run P 6 s = PMF.pure start ∧ start.pc = s.pc+6 ∧
      Placed a C A p b d qs P start z L ∧
      Metered (window a b d C qs) fromGrid (gridWrites A p d) P s z (6+fuel A d qs) L ∧
      run P (6+fuel A d qs) s = PMF.pure z ∧ z.pc = L ∧ z.halted = false ∧
      readback z.mem = GridSolve.positions A d ∧
      z.time ≤ s.time + gridFee a b d L C A := by
  intro qs b C L
  have loc : At P s.pc (fragment ctl (lowered fromGrid) s.pc) := here
  have top := (tight h.layout C d).top
  obtain ⟨z, out, go⟩ := metered grid_checked
    (le_trans (show (lowered fromGrid).size ≤ 256 by rw [grid_size]; decide) top.le)
    (grid_exact rep full hn h) live
  have paid := go P loc L le_rfl
  obtain ⟨u, step, args, _, _⟩ := handoff_exact h
  obtain ⟨start, mem, pc, awake, prep⟩ := step s rfl
  subst u
  have beginRun := (prep P live loc.first _ le_rfl).run
  have code : At P start.pc (program start.pc) := by rw [pc]; exact loc.second
  obtain ⟨last, advance⟩ := placed rep full hn h.layout (grid_positive A) args (awake live)
  have next := advance P code L (by rw [pc]; exact le_rfl)
  have eq : last = z := by
    have path := paid.span.run
    rw [run_add, beginRun, PMF.pure_bind, next.execution.span.run] at path
    exact ExpLoop.same_state path
  subst last
  exact ⟨start,z,beginRun,pc,next,paid,paid.span.run,paid.pc,paid.live,out.positions,
    grid_cost h.layout paid⟩

#print axioms grid_fields_le
#print axioms grid_cost
#print axioms from_grid

end CVPRelease.GridFilter
