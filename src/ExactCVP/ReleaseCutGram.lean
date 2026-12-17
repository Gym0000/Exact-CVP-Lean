import ExactCVP.ReleaseGramActual
import ExactCVP.ReleaseCutGramSpace
import ExactCVP.ReleaseCutGramQueryTest

/-!
# A caller-selected prefix of the fraction-free Gram calculation

* `cutText` is one fixed fragment, relocated by `cutProgram`. The ABI is
  `GramRAM.FullInput` with the visit count in register 217. The two arrays
  each have n basis columns of length m and one final target.
* `cut_exact`, `cut_runs` and `program` give the exact path, composable
  call and arbitrary live placement. `physical` chooses the uniform window.
  `rate` gives the exact instruction count, including copy and loop exits.
* `Execution.cuts` splits the same host run at any earlier pivot.
  `Execution.visit` relates consecutive resident tables by exact division.
* `release` combines the execution with a sparse peak bound at every
  prefix, allowing arbitrary old scratch and incoming peak values.
* `client` and `all_cuts` read the scaled integer table and the projected
  rational query from the cleared input. The original denominator product
  is used only for rational interpretation of the returned words.
-/

namespace CVPRelease.CutGram

open LinftySVP.Algorithm (State Program run run_add bits space)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open GramCore (Column Data)
open GramRAM (stageTicks GramLayout Snapshot)

variable {m n p q w k : ℕ} {A : Data m n} {t : Column m}
    {W : Window} {P : Program} {s z : State}

/-- Exact marginal cost of extending a cut by one more pivot. Both
calls pay for precisely one copy and one final failed test. -/
theorem next_ticks (m : ℕ) (hk : k < n) :
    ticks m n (k+1) = ticks m n k + (n-k)*(23*m+17) + 10*m + 25 := by
  rw [← head_end m hk, ← head_end m hk.le, headTicks, GramRAM.stage_rate]
  omega

/-- A single budget for all cuts, attained at the full cut. -/
theorem uniform_ticks (m : ℕ) (hk : k ≤ n) :
    ticks m n k ≤ GramRAM.fullTicks m n + n ∧
    (ticks m n k = GramRAM.fullTicks m n + n ↔ k = n) := by
  have split := split_ticks m hk
  have exitCost : 3 ≤ GramRAM.gramTicks m (n-k) := by
    cases n-k <;> rw [GramRAM.gramTicks]
    omega
  refine ⟨by omega, fun _ => by omega, ?_⟩
  rintro rfl
  exact full_ticks m k

/-- At each executed visit, the two actual successive tables satisfy
the exact signed update identities, including every target coordinate.
The time split includes both the test and its physical back edge. -/
theorem Execution.visit (h : Execution W P s z p q w A t k)
    (ind : LinearIndependent ℚ (GramCore.basis A).col) (i : Fin n) (hi : i.val < k) :
    ∃ a b, run P (headTicks m n i.val) s = PMF.pure a ∧
      run P (1 + (stageTicks m (n-i.val)+1) + 2) a = PMF.pure b ∧
      a.pc = s.pc+13 ∧ b.pc = s.pc+13 ∧ a.halted = false ∧ b.halted = false ∧
      Head p q A t k i.val a.mem ∧ Head p q A t k (i.val+1) b.mem ∧
      GramInteger.ExactStep A t i (readTable a.mem p m n) (readTable b.mem p m n) ∧
      run P (loopTicks m (n-k) (k-(i.val+1))) b = PMF.pure z := by
  obtain ⟨a, first, pc, alive, before, _⟩ := h.cuts i.val hi.le
  obtain ⟨b, second, nextPC, running, after, tail⟩ := h.cuts (i.val+1) hi
  rw [headTicks, run_add, first, PMF.pure_bind] at second
  refine ⟨a, b, first, second, pc, nextPC, alive, running, before, after, ?_, tail⟩
  rw [table_eq before.table, table_eq after.table]
  exact GramInteger.run_step_exact ind t i

/-- The tighter determinant storage bound holds for the whole physical
table, including frozen columns, at every witnessed cut. -/
theorem Execution.tables (h : Execution W P s z p q w A t k)
    (ind : LinearIndependent ℚ (GramCore.basis A).col) (small : GramRAM.Small w A t) :
    let bound := GramInteger.Bounded w (GramInteger.storeBits m n w)
    (readTable z.mem p m n = GramCore.run A t k ∧ bound (readTable z.mem p m n)) ∧
    ∀ i ≤ k, ∃ y, run P (headTicks m n i) s = PMF.pure y ∧
      readTable y.mem p m n = GramCore.run A t i ∧ bound (readTable y.mem p m n) := by
  intro bound
  have fits (i : ℕ) : bound (GramCore.run A t i) :=
    GramInteger.run_bounded ind small.1 small.2 i
  have last := table_eq h.placed.result.final
  refine ⟨⟨last, last.symm ▸ fits k⟩, ?_⟩
  intro i hi
  obtain ⟨y, path, _, _, head, _⟩ := h.cuts i hi
  have eq := table_eq head.table
  exact ⟨y, path, eq, eq.symm ▸ fits i⟩

/-- Complete integer call in any covering window. The transfer proof
and the bound on changed words are consequences of the entry data.
The caller can use `layout` to choose the window automatically. -/
theorem release (lay : GramLayout W p q m n) (input : CutInput p q A t k s.mem)
    (hk : k ≤ n) (ind : LinearIndependent ℚ (GramCore.basis A).col)
    (small : GramRAM.Small w A t) (wide : 3*GramActual.field m n w ≤ W.width)
    (live : s.halted = false) (here : At P s.pc (cutProgram s.pc)) :
    Runs W cutText s.mem (ticks m n k) (writes p m n)
      (Snapshot p q A t (GramCore.run A t k) k) ∧
    PrefixIn cutText s.mem (ticks m n k) (writes p m n) ∧
    ∃ z, Execution W P s z p q w A t k ∧
      run P (ticks m n k) s = PMF.pure z ∧ z.pc = s.pc+86 ∧ z.halted = false ∧
      Snapshot p q A t (GramCore.run A t k) k z.mem ∧
      readTable z.mem p m n = GramCore.run A t k ∧ z.mem 217 = 0 ∧
      SameOutside (writes p m n) s.mem z.mem ∧
      z.time ≤ s.time + W.unit (s.pc+86) * ticks m n k ∧
      z.peak ≤ max s.peak (space s.mem + extraSpace W (s.pc+86) m n) ∧
      ∀ j ≤ ticks m n k, ∀ y ∈ (run P j s).support,
        SameOutside (writes p m n) s.mem y.mem ∧
        (∀ a, y.mem a = s.mem a ∨ bits (y.mem a) ≤ 2*(W.env (s.pc+86)).width) ∧
        space y.mem ≤ space s.mem + extraSpace W (s.pc+86) m n ∧
        y.peak ≤ max s.peak (space s.mem + extraSpace W (s.pc+86) m n) := by
  obtain ⟨cert, pre, z, h⟩ := program lay input hk ind small wide live here
  have transfers := cut_transfers lay input hk ind small wide
  have member : z ∈ (run P (ticks m n k) s).support := by rw [h.law]; simp
  have out := h.placed.result
  exact ⟨cert.result (fun _ _ done => done.final), pre, z, h, h.law, h.pc, h.live,
    out.final, table_eq out.final, out.exhausted, h.placed.frame, h.time,
    (h.sparse lay transfers live here le_rfl member).2, fun j hj y hy =>
      ⟨(h.frames j hj y hy).2.1, h.changed transfers live here hj hy,
        h.sparse lay transfers live here hj hy⟩⟩

#print axioms cutText
#print axioms cutProgram
#print axioms length
#print axioms clean
#print axioms loopTicks
#print axioms ticks
#print axioms next_ticks
#print axioms uniform_ticks
#print axioms extraSpace
#print axioms readTable
#print axioms readProjection
#print axioms readTarget
#print axioms cut_exact
#print axioms cut_runs
#print axioms cut_placed
#print axioms program
#print axioms physical
#print axioms Execution.visit
#print axioms Execution.tables
#print axioms release
#print axioms all_cuts
#print axioms client
#print axioms zero_cut
#print axioms full_cut
#print axioms empty
#print axioms one_of_two
#print axioms both_of_two
#print axioms fractional_query
#print axioms relocated_outside

end CVPRelease.CutGram
