import ExactCVP.ReleasePickScanComplete

/-! # Physical boundary tests on unreduced words -/

namespace CVPRelease.PickScan

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)

open ExpLoop (Exact)

variable {m b : ℕ} {d : Arrays} {u : Memory} {p : Fraction} {s : ℚ}

theorem empty_exact (hs : Represents p s) (h : Input Fin.elim0 d b p u) :
    Exact (scanWindow Fin.elim0 d b p) scan u 9 scanWrites (Cursor b p 0 0) := by
  have sep : Apart d 0 scanWrites := ⟨fun j => j.elim0, fun j => j.elim0⟩
  have eq : (Pick.scan (m := 0) Fin.elim0 b s).val = 0 := rfl
  have run := scan_exact (tight ..) le_rfl sep (xs := Fin.elim0) (fun j => j.elim0) hs h
  rw [scanSteps, eq] at run
  exact run

/-- The first entry is exactly the threshold at budget one and s² = 1/2.
A failure precedes a zero and a second equality. -/
def sample (j : Fin 4) : Fraction :=
  if j.val = 0 then ⟨12,6⟩ else if j.val = 1 then ⟨21,7⟩
  else if j.val = 2 then ⟨0,11⟩ else ⟨4,2⟩

def values (j : Fin 4) : ℚ :=
  if j.val = 1 then 3 else if j.val = 2 then 0 else 2

def half : Fraction := ⟨6,12⟩
def halfValue : ℚ := ⟨1,2,by decide,by decide⟩

theorem sample_exact (j : Fin 4) : Represents (sample j) (values j) := by
  fin_cases j <;> constructor <;> norm_num [sample, values]

theorem half_exact : Represents half halfValue := by
  constructor <;> first | decide | (rw [← Rat.num_div_den halfValue]; norm_num [half, halfValue])

theorem sample_cuts :
    (Pick.scan values 1 halfValue).val = 1 ∧ Pick.visits (Pick.scan values 1 halfValue) = 2 ∧
    (Pick.scan values 2 halfValue).val = 4 ∧ (Pick.scan values 0 halfValue).val = 0 ∧
    (Pick.scan values 1 0).val = 0 ∧ difference 1 half (sample 0) = 0 ∧
    0 < difference 1 half (sample 1) ∧ difference 1 half (sample 2) < 0 := by decide

theorem stop_exact (sep : Apart d 4 scanWrites) (h : Input sample d 1 half u) :
    Exact (scanWindow sample d 1 half) scan u 40 scanWrites (Cursor 1 half 1 0) := by
  have path := scan_exact (tight ..) le_rfl sep sample_exact half_exact h
  rw [scanSteps, sample_cuts.1] at path
  exact path

theorem pass_all_exact (sep : Apart d 4 scanWrites) (h : Input sample d 2 half u) :
    Exact (scanWindow sample d 2 half) scan u 77 scanWrites (Cursor 2 half 4 0) := by
  have path := scan_exact (tight ..) le_rfl sep sample_exact half_exact h
  rw [scanSteps, sample_cuts.2.2.1] at path
  exact path

theorem zero_budget_exact (sep : Apart d 4 scanWrites) (h : Input sample d 0 half u) :
    Exact (scanWindow sample d 0 half) scan u 23 scanWrites (Cursor 0 half 0 0) := by
  have path := scan_exact (tight ..) le_rfl sep sample_exact half_exact h
  rw [scanSteps, sample_cuts.2.2.2.1] at path
  exact path

theorem zero_scale_exact (sep : Apart d 4 scanWrites) (h : Input sample d 1 ⟨0,19⟩ u) :
    Exact (scanWindow sample d 1 ⟨0,19⟩) scan u 23 scanWrites (Cursor 1 ⟨0,19⟩ 0 0) := by
  have hs : Represents ⟨0,19⟩ 0 := by constructor <;> norm_num
  have path := scan_exact (tight ..) le_rfl sep sample_exact hs h
  rw [scanSteps, sample_cuts.2.2.2.2.1] at path
  exact path

/-- The last entry also passes by equality. -/
theorem ties_exact (sep : Apart d m scanWrites)
    (h : Input (fun _ : Fin m => ⟨4,2⟩) d 1 half u) :
    Exact (scanWindow (fun _ : Fin m => ⟨4,2⟩) d 1 half) scan u (9+17*m) scanWrites
      (Cursor 1 half m 0) := by
  have repr : Represents ⟨4,2⟩ 2 := by constructor <;> norm_num
  have hx : ∀ _ : Fin m, Represents ⟨4,2⟩ 2 := fun _ => repr
  have path := scan_exact (tight ..) le_rfl sep hx half_exact h
  obtain ⟨bound, _, fail⟩ := scan_spec hx half_exact 1
  have eq : (Pick.scan (fun _ : Fin m => 2) 1 halfValue).val = m := by
    apply le_antisymm bound
    exact le_of_not_gt fun lt => (by decide : ¬0 < difference 1 half ⟨4,2⟩) (fail lt)
  rw [scanSteps, eq, ite_eq_right (lt_irrefl m), Nat.add_zero] at path
  exact path

/-- At rank four and index one this variance makes r² exactly 1/2. -/
def variance : Fraction := ⟨6, 12 * (8:ℤ)^16⟩
def varianceValue : ℚ := ⟨1, 2 * Nat.pow 8 16, by decide, by decide⟩

theorem variance_exact : Represents variance varianceValue := by
  refine ⟨by decide, by decide, ?_⟩
  rw [← Rat.num_div_den varianceValue]
  norm_num [variance, varianceValue, Nat.pow_eq]

theorem score_values :
    Pick.N 4 = 8 ∧ power 4 1 = 8^24 ∧ (Pick.lowerCut values varianceValue 4 1).val = 1 ∧
    (Pick.upperCut values varianceValue 4 1).val = 4 ∧ Pick.gap values varianceValue 4 1 = 3 ∧
    pairSteps (Pick.lowerCut values varianceValue 4 1) (Pick.upperCut values varianceValue 4 1)
      = 130 := by decide

/-- The clamp is exercised on a negative difference, not just on a tie. -/
theorem clamp_negative (h : PairInput sample d half 0 0 u) (sep : Apart d 4 pairWrites) :
    Runs (pairWindow sample d half 0 0) pair u (visitsCost values halfValue 0 0)
      pairWrites (fun v => v 33 = 1 ∧ v 20 = 0 ∧ v 34 = 0) := by
  apply (pair_intrinsic sep sample_exact half_exact h).result
  rintro v _ ⟨out, _⟩
  rw [out.lo, out.hi, out.gap]
  decide

#print axioms empty_exact
#print axioms stop_exact
#print axioms pass_all_exact
#print axioms zero_budget_exact
#print axioms zero_scale_exact
#print axioms ties_exact
#print axioms score_values
#print axioms clamp_negative

end CVPRelease.PickScan
