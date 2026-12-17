import ExactCVP.ReleaseDigitRAMPlaced

/-! # Passing the actual output words to the mathematical reverse solve -/

namespace CVPRelease.DigitRAM

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Tiny (leafCount window)
open Backsolve (Table Vec digits solve Target)
open Edge (rowView)

variable {out n a r : ℕ} {m u : Memory} {W : Window}
  {C : Table n} {b : Vec n} {A : Spec.Basis r n} {t : Fin r → ℚ}

theorem Output.vector (h : Output out n a u) : rowView u out n = digits n a :=
  funext h.values

theorem Output.array (h : Output out n a u) : WordsAt u out (List.ofFn (digits n a)) :=
  Edge.rowAt_iff_words.mp h.values

theorem Output.bound (h : Output out n a u) : (u 220).toNat = leafCount n := by
  rw [h.count, Int.toNat_natCast]

/-- Comparison of two physical output arrays, using the count returned
by the first call. The two destinations may be different. -/
theorem Output.equal_iff {out' a' : ℕ} (h : Output out n a u) (g : Output out' n a' m) :
    rowView u out n = rowView m out' n ↔ a % (u 220).toNat = a' % (u 220).toNat := by
  rw [h.vector, g.vector, h.bound, digits_eq_iff]

theorem Output.fits (h : Output out n a u) : Edge.Fits (n+3) (rowView u out n) := by
  rw [h.vector]
  exact Backsolve.digit_fits n a

/-- The consumer reads the physical vector. The identity holds for every
integer table, target and ordinal, even when no basis is given. -/
theorem Output.solve_eq (h : Output out n a u) (C : Table n) (b : Vec n) :
    solve C b (rowView u out n) n = solve C b (digits n a) n := by
  rw [h.vector]

theorem Output.leaf (h : Output out n a u) (target : Target C b A t)
    (ha : a < leafCount n) :
    solve C b (rowView u out n) n = MixedRadix.decode A t (Tiny.table A) a :=
  (h.solve_eq C b).trans (Backsolve.leaf target ha)

/-- The reduced ordinal is computed here only in the specification.
In particular a call at the exclusive bound gives the first leaf again. -/
theorem Output.wrapped (h : Output out n a u) (target : Target C b A t) :
    solve C b (rowView u out n) n =
      MixedRadix.decode A t (Tiny.table A) (a % (u 220).toNat) := by
  rw [h.bound, h.vector, ← digits_mod n a]
  exact Backsolve.leaf target (Nat.mod_lt _ (MixedRadix.count_pos n))

/-- A single call with the ordinal register set to zero initializes both the
array and enumeration bound. No count or table is assumed in memory. -/
theorem first (sep : Separate out n) (args : Args out n 0 m) :
    Runs (machineWindow out n 0) text m (ticks n) (writes out n) (fun u =>
      Output out n 0 u ∧ 0 < (u 220).toNat ∧ (u 220).toNat = leafCount n ∧
      (∀ i : Fin n, u (out+i.val) = -(window i.val : ℤ)) ∧
      SameOutside (writes out n) m u) := by
  obtain ⟨_, path, done⟩ := exact_run (concrete_layout sep 0) args
  exact path.runs ⟨done, done.bound.symm ▸ MixedRadix.count_pos n, done.bound,
    fun i => (done.values i).trans (zero_digit i), path.frame⟩

/-- The same window works for every ordinal below the first call's return.
The caller supplies its ordinary three registers on each invocation. -/
theorem reuse {start : Memory} (init : Output out n 0 start) (sep : Separate out n)
    (ha : a < (start 220).toNat) (args : Args out n a m) :
    Runs (machineWindow out n 0) text m (ticks n) (writes out n) (Output out n a) := by
  rw [init.bound] at ha
  have eq : machineWindow out n a = machineWindow out n 0 := by
    unfold machineWindow
    rw [width_valid ha, width_valid (MixedRadix.count_pos n)]
  rw [← eq]
  exact runs (concrete_layout sep a) args

/-- The only physical routine in this contract is the digit writer.
The equation in the postcondition is a mathematical consumer of its words. -/
theorem leaf_run (lay : Layout W out n a) (args : Args out n a m)
    (target : Target C b A t) (ha : a < leafCount n) :
    Runs W text m (ticks n) (writes out n) (fun u =>
      Output out n a u ∧ solve C b (rowView u out n) n =
        MixedRadix.decode A t (Tiny.table A) a) := by
  obtain ⟨_, path, done⟩ := exact_run lay args
  exact path.runs ⟨done, done.leaf target ha⟩

/-- Reading each completed array in ordinal order recovers the ordered
leaf list, with multiplicities, using the physical first return as limit. -/
theorem enumeration (target : Target C b A t) (mem : ℕ → Memory)
    (init : Output out n 0 (mem 0))
    (outputs : ∀ j < (mem 0 220).toNat, Output out n j (mem j)) :
    (List.range (mem 0 220).toNat).map (fun j => solve C b (rowView (mem j) out n) n) =
      (Tiny.explore A t (Tiny.table A) n (fun _ => 0)).leaves := by
  rw [init.bound] at outputs ⊢
  rw [← Backsolve.enumeration target]
  exact List.map_congr_left fun j hj => (outputs j (List.mem_range.mp hj)).solve_eq C b

#print axioms Output.solve_eq
#print axioms Output.equal_iff
#print axioms Output.leaf
#print axioms Output.wrapped
#print axioms first
#print axioms reuse
#print axioms leaf_run
#print axioms enumeration

end CVPRelease.DigitRAM
