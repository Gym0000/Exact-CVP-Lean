import ExactCVP.ReleaseShotStoreCall

/-!
# Resident result tables and projected SVP queries

The row extension below uses the same integer table representation as
ScoreRAM. Read the saved flag along with the row to recover the full
option-valued law, including the distinction between zero and rejection.
-/

namespace CVPRelease.ShotStore

open LinftySVP.Algorithm (Program State Memory)
open Guest (Placed)
open CVPRelease.Flow (Exit)
open SVPBoost (Reply Ready Trial)
open Spec (Basis svpBits Shortest)
open Edge (RowAt TableAt)
open Split (IntTable)
open scoped ENNReal

variable {P S : Program} {s t : State} {m v : Memory} {x : List Bool}
  {F p out d dest l w n T base rows : ℕ} {r : Reply n} {X : IntTable rows n}
  {μ : PMF (Exit (Reply n))} {z : Exit (Reply n)}

theorem observe_saved (bit : m 2 = flag r) (row : RowAt m dest (r.getD 0)) :
    Decode.observe n dest m = r := by
  cases r with
  | none => simp [Decode.observe, bit, flag]
  | some y =>
    rw [Decode.observe, ite_eq_left (show m 2 = 1 from bit)]
    exact congrArg some (funext row)

theorem extend_table (old : TableAt m base X) (high : 258 ≤ base)
    (prior : ∀ a, 258 ≤ a → a < base+rows*n → v a = m a)
    {last : Spec.Coeff n} (new : RowAt v (base+rows*n) last) :
    TableAt v base (Fin.snoc X last : IntTable (rows+1) n) := by
  intro j
  cases j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, Fin.val_last]
    exact new
  | cast i =>
    rw [Fin.snoc_castSucc, Fin.val_castSucc]
    intro k
    have := Edge.row_end i n
    exact (prior _ (by omega) (by omega)).trans (old i k)

theorem Returned.append_table (h : Returned P F d (base+rows*n) l w r s t)
    (high : 258 ≤ base) (old : TableAt s.mem base X) :
    TableAt t.mem base (Fin.snoc X (r.getD 0) : IntTable (rows+1) n) ∧
    t.mem 126 = ((base+(rows+1)*n : ℕ) : ℤ) := by
  refine ⟨extend_table old high h.previous h.result.row, ?_⟩
  rw [Nat.succ_mul, ← Nat.add_assoc]
  exact h.result.ptr

theorem Shot.append_table (h : Shot P S F p out d (base+rows*n) l n T s x μ)
    (hz : z ∈ μ.support) (high : 258 ≤ base) (old : TableAt s.mem base X) :
    TableAt z.state.mem base (Fin.snoc X (z.value.getD 0) : IntTable (rows+1) n) ∧
    z.state.mem 126 = ((base+(rows+1)*n : ℕ) : ℤ) := by
  obtain ⟨_, _, _, _, ptr, row, prior⟩ := h.result hz
  refine ⟨extend_table old high prior row, ?_⟩
  rw [Nat.succ_mul, ← Nat.add_assoc]
  exact ptr

theorem Shot.flag_law (h : Shot P S F p out d dest l n T s x μ) :
    μ.map (fun z => Decode.observe n dest z.state.mem) = Decode.kernel S x T n := by
  rw [← h.law, PMF.map, PMF.map]
  apply CVPRelease.Flow.bind_on
  intro z hz
  obtain ⟨_, _, bit, _, _, row, _⟩ := h.result hz
  exact congrArg PMF.pure (observe_saved bit row)

/-- A successful sample is witnessed by the actual saved row in the
original column order. No spelling or correctness premise is used for
the remaining outcomes. -/
theorem Shot.success {b : ℕ} {Q : Basis b n}
    (h : Shot P S F p out d dest l n T s (svpBits Q) μ)
    (full : LinearIndependent ℚ Q.col) (sol : Trial S Q T) :
    (2 : ℝ≥0∞)/3 ≤ μ.toOuterMeasure {z | z.state.mem 2 = 1 ∧
      Shortest Q (Edge.rowView z.state.mem dest n)} := by
  have bound := Decode.kernel_success h.start.pos full sol
  rw [← h.law, PMF.toOuterMeasure_map_apply] at bound
  apply bound.trans
  apply μ.toOuterMeasure_mono
  rintro z ⟨⟨a, eq, best⟩, hz⟩
  obtain ⟨_, _, bit, _, _, row, _⟩ := h.result hz
  change z.value = some a at eq
  rw [eq] at row bit
  exact ⟨bit, (show Edge.rowView z.state.mem dest n = a from funext row).symm ▸ best⟩

/-- Specialization to a proper projected cut. The physical segment ends
at the caller's next instruction and uses exactly the original kernel. -/
theorem projected_shot {b : ℕ} (A : Basis b n) (i : Fin n)
    (st : Ready F p out d (n-i.val) s (svpBits (Projector.image A i.val)))
    (high : 258 ≤ dest) (before : dest+(n-i.val) ≤ p)
    (left : s.mem 125 = (l : ℤ)) (ptr : s.mem 126 = (dest : ℤ)) (pos : 0 < l)
    (pl : Placed P s.pc (shotCode S s.pc))
    (full : LinearIndependent ℚ A.col) (sol : Trial S (Projector.image A i.val) T) :
    ∃ μ, Shot P S F p out d dest l (n-i.val) T s (svpBits (Projector.image A i.val)) μ ∧
      (2 : ℝ≥0∞)/3 ≤ μ.toOuterMeasure {z | z.state.mem 2 = 1 ∧
        Shortest (Projector.image A i.val) (Edge.rowView z.state.mem dest (n-i.val))} := by
  obtain ⟨μ, h⟩ := shot st high before left ptr pos pl sol.1
  exact ⟨μ, h, h.success (Projector.image_independent A full i.val) sol⟩

end CVPRelease.ShotStore
