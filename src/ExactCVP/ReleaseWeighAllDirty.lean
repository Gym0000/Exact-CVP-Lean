import ExactCVP.ReleaseWeighAllBoundary

/-!
# A live call at PC one over arbitrary caller memory

Install a single zero score with denominator seven. Supply stale negative
outputs and an invalid old minimum. The returned minimum must have the
original denominator even though the value of the score is zero.
-/

namespace CVPRelease.WeighAll

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits ratBits_le)
open IntegerTable (build rowText rowWrites RowInputs coinWidth)
open Suffix (minimum lookup)

namespace Boundary

noncomputable def dirty (m : Memory) : Memory :=
  let x := (((m.update 215 99).update 216 0).update 260 (-3)).update 261 (-5)
  let y := (((x.update 210 1).update 217 2).update 218 2).update 220 258
  ((((y.update 221 1).update 222 260).update 223 261).update 258 0).update 259 7

noncomputable def caller : Program := .const 20 0 :: fragment ctl (lowered fullText) 1

noncomputable def entry (m : Memory) : State := {init (dirty m) with pc := 1}

private theorem code (m : Memory) :
    At caller (entry m).pc (fragment ctl (lowered fullText) (entry m).pc) := by
  change At caller 1 (fragment ctl (lowered fullText) 1)
  intro j _
  rw [Nat.add_comm]
  rfl

theorem dirty_execution (m : Memory) :
    ∃ z : State, ∃ n ≤ 796, run caller n (entry m) = PMF.pure z ∧
      z.pc = 185 ∧ z.halted = false ∧ z.mem 215 = 0 ∧ z.mem 216 = 7 ∧
      z.mem 260 = 2 ∧ z.mem 261 = 2 ∧ z.mem 25 = 2 ∧
      (∀ j ≤ n, ∀ y ∈ (run caller j (entry m)).support,
        y.mem 258 = 0 ∧ y.mem 259 = 7 ∧ y.mem 262 = m 262) ∧
      Priced 262 3 2 1 fullText (entry m) z 796 := by
  let v : Fin 1 → Fraction := fun _ => ⟨0, 7, by decide⟩
  let Q : Fraction := ⟨2, 2, by decide⟩
  have layout : FullLayout (window 262 3 2 1) 258 260 261 1 :=
    ⟨⟨⟨by decide, by decide⟩, by decide, Or.inl le_rfl, by decide⟩,
      by decide, Or.inl (by decide), Or.inl le_rfl, le_rfl⟩
  have input : Inputs (entry m).mem 258 260 1 v Q := by
    change Inputs (dirty m) _ _ _ _ _
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    all_goals simp [dirty, Finsupp.update_apply, v, Q]
  have addr : (entry m).mem 223 = 261 := by
    change dirty m 223 = _
    simp [dirty, Finsupp.update_apply]
  have eq (i j : Fin 1) : values v i = values v j := rfl
  have hQ : 0 < Q.value := by decide
  obtain ⟨z, n, h, price⟩ := full_placed layout le_rfl (by decide) hQ
    (fun _ => by decide : ∀ i, fieldBits (v i) ≤ 3) (by decide) (by decide) input addr rfl (code m)
  obtain ⟨path, _, during, _⟩ := h.placed caller (code m)
  obtain ⟨i, best, _⟩ := h.result.table.best
  have weight := (h.result.table.cell 0).trans
    (congrArg (Nat.cast : ℕ → ℤ) (equal_weight (by decide) hQ eq 1 0))
  have total := h.result.cell 0
  change z.mem 261 = (Prefix.mass _ 1 : ℤ) at total
  rw [equal_prefix (by decide) hQ eq 1 1 le_rfl] at total
  refine ⟨z, n, h.count, path, h.pc, h.live, best.num, best.den, weight, total,
    h.result.last.symm.trans total, ?_, price⟩
  intro j hj y hy
  obtain ⟨_, ⟨source, _⟩, high⟩ := during j hj y hy
  refine ⟨source.num 0, source.den 0, (high 262 (by decide) (by simp)).trans ?_⟩
  change dirty m 262 = _
  simp [dirty, Finsupp.update_apply]

end Boundary

#print axioms Boundary.dirty_execution

end CVPRelease.WeighAll
