import ExactCVP.ReleaseCorrPassCost

/-! # Prefix observations from the original PC -/

namespace CVPRelease.CorrPass

open LinftySVP.Algorithm (Program State run bits)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Layered (AtSteps)
open Spec (Basis Coeff)
open Correction (count)
open CorrInit (Config)
open CorrBatch (Rows)

variable {m n k a q : ℕ} {p : Config} {B : Basis m n}
  {t : Fin m → ℚ} {us R past rest : List (Coeff n)} {x : Coeff n}
  {P : Program} {s y v z : State}

/-- Bit growth for *all* intermediate points and every signed survivor,
including repetitions and stationarity before fuel is exhausted. -/
theorem coordinate_width (B : Basis m n) (t : Fin m → ℚ) (us R : List (Coeff n)) (cap : ℕ) :
    let b := CorrBatch.inputWidth R us + (2*cap+1).size
    (∀ x ∈ R, ∀ j ≤ cap, ∀ i, bits (CVP.FixedMoves.walk B t us x j i) ≤ b) ∧
    ∀ x ∈ CleanList.survivors B t us R cap, ∀ i, bits (x i) ≤ b := by
  intro b
  have move := (CorrBatch.inputWidth_le.mp (le_refl (CorrBatch.inputWidth R us))).2
  have walk (x : Coeff n) (hx : x ∈ R) (j : ℕ) (hj : j ≤ cap) (i : Fin n) :
      bits (CVP.FixedMoves.walk B t us x j i) ≤ b :=
    (CorrBatch.terminal_bits (cap := j) (CorrBatch.root_bits hx us) move i).trans
      (Nat.add_le_add_left (Nat.size_le_size (by omega)) _)
  refine ⟨walk, ?_⟩
  rw [CleanList.survivors_eq]
  intro z hz
  obtain ⟨x, hx, eq⟩ := List.mem_filterMap.mp hz
  obtain ⟨j, hj, _, endAt⟩ := CVP.FixedMoves.correct_spec B t us x cap
  change (CVP.FixedMoves.correct B t us cap x).1 = some z at eq
  rcases endAt with ⟨_, fail⟩ | ⟨_, _, ok⟩
  · rw [fail] at eq
    contradiction
  · rw [ok] at eq
    exact (Option.some.inj eq) ▸ walk x hx j hj

namespace Execution

/-- At each input position, locate the physical load, resident invocation
and conditional write, and retain the resulting output prefix at all later
clocks. The position is specified by a list split, so it handles duplicates. -/
theorem visit_at (r : Execution p B t us (past ++ x::rest) a q P s y v z k) :
    let d := params p B t us (past ++ x::rest) s.pc
    let prev := CleanList.survivors B t us past p.cap
    let filled := CleanList.survivors B t us (past ++ [x]) p.cap
    ∃ i u j w f, prepTicks n+k = i+j+f ∧ run P i s = PMF.pure u ∧
      CorrBatch.Visit d P (a+past.length*n) (q+prev.length*n) prev.length rest.length x u w j ∧
      run P f w = PMF.pure z ∧ ∀ l ≤ f, ∀ c ∈ (run P l w).support, Rows c.mem q filled := by
  intro d prev filled
  obtain ⟨i, u, j, w, f, len, entry, visit, last, keep⟩ := r.batch.visit_at
  have before : prev = d.survivors past := CleanList.survivors_eq ..
  have full : filled = d.survivors past ++ d.out x := by
    unfold filled
    rw [CleanList.survivors_eq]
    change d.survivors (past ++ [x]) = _
    rw [show d.survivors (past ++ [x]) = d.survivors past ++ d.survivors [x] from
      List.filterMap_append, d.survivors_cons]
    exact congrArg (d.survivors past ++ ·) (List.append_nil _)
  rw [before, full]
  exact ⟨prepTicks n+i, u, j, w, f, by omega, (r.resume i).trans entry, visit, last, keep⟩

variable (r : Execution p B t us R a q P s y v z k)
include r

theorem output_width (i : ℕ) (x : Coeff n)
    (get : (CleanList.survivors B t us R p.cap)[i]? = some x) (j : Fin n) :
    bits (z.mem (q+i*n+j.val)) ≤ CorrBatch.inputWidth R us + (2*p.cap+1).size := by
  rw [r.dense.2.2.1 i x get j]
  exact (coordinate_width B t us R p.cap).2 x (List.mem_iff_getElem?.mpr ⟨_, get⟩) j

/-- The window of the released initializer includes the natural cap.
The write frame above the arrays holds even when that cap is very large. -/
theorem access :
    let d := params p B t us R s.pc
    AtSteps P (prepTicks n+k) s (Correction.Access (max (p.window m).hi d.cells)
      (max (prepTime p m n R.length s.pc) d.operandBound)) := by
  intro d
  have early := Correction.paid_access r.front.law r.prepSpan.prefix r.cost.1
  apply Correction.append_access r.front.law
  · exact fun i hi w hw live op get =>
      (early i hi w hw live op get).mono (le_max_left ..) (le_max_left ..)
  · exact fun i hi w hw live op get =>
      (r.batch.access i hi w hw live op get).mono (le_max_right ..) (le_max_right ..)

theorem addresses :
    let d := params p B t us R s.pc
    PrefixBounds P s (prepTicks n+k) (max (p.window m).hi d.cells)
      (max (prepTime p m n R.length s.pc) d.operandBound) :=
  Correction.prefix_of_access r.access

end Execution

#print axioms coordinate_width
#print axioms Execution.visit_at
#print axioms Execution.output_width
#print axioms Execution.addresses

end CVPRelease.CorrPass
