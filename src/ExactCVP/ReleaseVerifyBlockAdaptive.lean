import ExactCVP.ReleaseVerifyBlockRuns
import ExactCVP.ReleaseAdaptive

/-!
# A physical leaf connector for the adaptive block tree

The numerical bound is uniform over all reply lists. In particular it
does not depend on a legal or correct solver, a good multiplier or a
successful verification. The connector is charged at the actual PC.
-/
namespace CVPRelease.VerifyBlock

open CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main
open RSA.RAM.Lib

variable {N P base L v l m d : ℕ} {W : Window} {hN : 0 < N} {x : Block N}
  {r : Option ℕ} {H : Program} {s t : State} {xs : List (Walk.Query P × Bool)}

/-- Every positive answer selects one of four successive integer targets. -/
theorem four_bound {ask : ℕ → Walk.Tree P Bool} (tr : (Walk.four ask m).Trace xs (some v)) :
    v ≤ 2*m + 3 := by
  unfold Walk.four at tr
  obtain ⟨_, _, a, _, _, tr⟩ := tr.chain_inv
  obtain ⟨_, _, b, _, _, tr⟩ := tr.chain_inv
  obtain ⟨_, _, c, _, _, tr⟩ := tr.chain_inv
  obtain ⟨_, _, e, _, _, tr⟩ := tr.chain_inv
  have eq : Walk.select m a b c e = some v := by
    generalize Walk.select m a b c e = o at tr ⊢
    cases tr
    rfl
  unfold Walk.select at eq
  split_ifs at eq <;> simp_all only [Option.some.injEq] <;> omega

/-- Add three to get a quantity that can at most double at a level. -/
theorem descend_bound {ask : ℕ → ℕ → Walk.Tree P Bool}
    (tr : (Walk.descend ask l m).Trace xs (some v)) : v + 3 ≤ (m+3) * 2^l := by
  induction l generalizing xs m with
  | zero =>
    rw [Walk.descend] at tr
    cases tr
    simp
  | succ l ih =>
    rw [Walk.descend] at tr
    obtain ⟨ys, zs, a, _, head, tail⟩ := tr.chain_inv
    cases a with
    | none => cases tail
    | some w =>
      have step : w + 3 ≤ (m + 3) * 2 := by have := four_bound head; omega
      rw [pow_succ', ← Nat.mul_assoc]
      exact (ih (xs := zs) (m := w) tail).trans (Nat.mul_le_mul_right _ step)

theorem block_width (tr : (Walk.block hN x P l d).Trace xs (some v)) : v.size ≤ l+2 := by
  have b : v + 3 ≤ (0+3)*2^l := descend_bound tr
  apply Nat.size_le.mpr
  rw [pow_add]
  omega

/-- The checked tree retains exactly the decision transcript of the search. -/
theorem append_verification (hN : 0 < N) (x : Block N) {tree : Walk.Tree P (Option ℕ)}
    (tr : tree.Trace xs r) :
    (tree.chain fun o => .leaf (verify hN x o)).Trace xs (verify hN x r) := by
  induction tr with
  | leaf a => exact .leaf _
  | call _ ih => exact .call ih

/-- This bound is chosen once per block and placement, before any votes. -/
def cap (W : Window) (L : ℕ) : Adaptive.Charge := ⟨29, time W L⟩

/-- The measured charge is the actual elapsed clock, with the exact tick
count. Its write prefix can be included in a larger caller footprint. -/
theorem Return.move (ret : Return W hN base x r H s t) (limit : s.pc + 32 ≤ L) :
    Adaptive.Move H writes (cap W L) s t ⟨ticks r, t.time - s.time⟩ := by
  have mono := FasterSVP.RAM.run_time_mono H (ticks r) s t ret.member
  exact ⟨⟨ret.run_eq, ret.live, (Nat.add_sub_of_le mono).symm, ret.targets⟩,
    ticks_le _, Nat.sub_le_iff_le_add'.mpr (ret.time_bound limit)⟩

theorem Return.move_into {E : Finset ℕ} {budget : Adaptive.Charge}
    (ret : Return W hN base x r H s t) (limit : s.pc + 32 ≤ L)
    (sub : writes ⊆ E) (cost : (cap W L).fits budget) :
    Adaptive.Move H E budget s t ⟨ticks r, t.time - s.time⟩ := by
  have actual := ret.move limit
  exact ⟨actual.path.enlarge sub, actual.bound.1.trans cost.1, actual.bound.2.trans cost.2⟩

/-- An arbitrary sequence of decisions, including inconsistent repeats, supplies
a candidate that fits this one accounting window. No cells are initialized here. -/
theorem ready_of_trace (tr : (Walk.block hN x P (height x) d).Trace xs r)
    (high : 256 < base) (input : Input s.mem base x r) :
    Ready (window base N (height x+2)) hN base x r s.mem :=
  input.ready hN high (room_window ..) (fits_of_height _ (Nat.le_add_right ..))
    (by rintro a rfl; exact block_width tr)

/-- An actual placed leaf with the exact state and transcript handed to
the verified tree. The live output observation is the tree's leaf value. -/
theorem adaptive_leaf (tr : (Walk.block hN x P (height x) d).Trace xs r)
    (high : 256 < base) (input : Input s.mem base x r) (live : s.halted = false)
    (here : At H s.pc (code s.pc)) (limit : s.pc + 32 ≤ L) :
    let w := window base N (height x+2)
    ∃ t, Return w hN base x r H s t ∧
      Adaptive.Move H writes (cap w L) s t ⟨ticks r, t.time - s.time⟩ ∧
      (Walk.checked hN x P (height x) d).Trace xs (BlockABI.observe N t.mem) ∧
      BlockABI.observe N t.mem = verify hN x r ∧ Input t.mem base x r := by
  obtain ⟨z, ret⟩ := placed (ready_of_trace tr high input) live here
  exact ⟨z, ret, ret.move limit, ret.read.symm ▸ append_verification hN x tr,
    ret.read, input.keep high ret.frame⟩

#print axioms cap
#print axioms four_bound
#print axioms block_width
#print axioms Return.move
#print axioms Return.move_into
#print axioms append_verification
#print axioms adaptive_leaf

end CVPRelease.VerifyBlock
