import ExactCVP.ReleaseTabSelectTestData

/-! Numerical checks of the complete returning call. -/

namespace CVPRelease.TabSelect

open LinftySVP.Algorithm (Memory Program State run addressBits bits bits_mul_bound)
open LinftySVP.Algorithm.Structured (SameOutside At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open Split (IntTable)
open Edge (Fits FitsTable TableAt RowAt)
open TableRows (distinct select score margin)

namespace Test

theorem key (z : Coeff 1) :
    ScoreRAM.score X y z = (3 * z 0)^2 + 81 := by
  norm_num [ScoreRAM.score, ScoreRAM.square, ScoreRAM.dot, Fin.sum_univ_two,
    Fin.sum_univ_one, X, y]

theorem min_key : TrimRAM.minimum (ScoreRAM.scores X y (distinct xs).get) = 81 := by
  let i : Fin (distinct xs).length := ⟨4, by decide +kernel⟩
  have zero : (distinct xs).get i 0 = 0 := by decide +kernel
  have eq : ScoreRAM.scores X y (distinct xs).get i = 81 := by
    rw [ScoreRAM.scores, key, zero]
    norm_num
  apply (TrimRAM.minimum_eq i _).trans eq
  intro j
  rw [eq, ScoreRAM.scores, key]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem sample_cost : dataWidth c X y xs = 5 ∧ DedupPayload.dataWidth xs.get = 2 ∧
    (distinct xs).length = 7 ∧ ticks 2 1 8 2 7 = 3810 ∧
    width 2 1 8 5 = 164 ∧ top 258 2 1 8 = 310 := by decide +kernel

theorem sample_words {v : Memory} (h : Result B c X y A t qSq xs v) :
    WordsAt v 298 [-1,2,-2,0,1] := by
  have data := h.dense
  rw [as_rows] at data
  have words := Edge.rowAt_iff_words.mp (Edge.tableAt_iff_flat.mp data)
  exact words

/-- The two boundary rows have scores 117, exactly 36 above the
observed minimum. Both survive together with zero, of the same parity.
The duplicate -2 survives at its later position after 2. -/
theorem signed_run (m : Memory) :
    Runs (window 310 2 1 8 5) selector (install m) 3810 (footprint B 8 1 7 5)
      (fun v => v 215 = 7 ∧ v 200 = 4 ∧ v 201 = 0 ∧ v 202 = 6 ∧
        v 203 = 24 ∧ v 204 = 24 ∧ v 220 = 81 ∧
        v 22 = 16 ∧ v 46 = -11 ∧ v 41 = 5 ∧
        TrimRAM.readRows 1 v = zs ∧ WordsAt v 298 [-1,2,-2,0,1] ∧
        v 297 = m 297 ∧ v 303 = m 303 ∧ v 305 = m 305) := by
  obtain ⟨w, b, k, budget, _, _⟩ := sample_cost
  have run := adjacent_run (xs := xs) (base := 258) (by decide) (input m) representation
  rw [sizedWindow, w, b, k, as_rows] at run
  change Runs (window 310 2 1 8 5) selector (install m) (ticks 2 1 8 2 7)
    (footprint B 8 1 7 5) (Result B c X y A t qSq xs) at run
  rw [budget] at run
  apply run.result
  intro v fr h
  have hd : v 215 = 7 := h.active.trans (by rw [k]; rfl)
  have len : v 41 = 5 := h.length.trans (by rw [as_rows]; rfl)
  have size : xs.length.size = 4 := (digits_eq _).symm.trans (by decide)
  have cap : v 22 = 16 := h.cap.trans (by rw [size]; decide)
  obtain ⟨diff, _, d, e, cubic, denom, _⟩ := h.returned
  have tails := preserved (base := 258) (p := 2) (n := 1) (u := 8) (k := 7) (r := 5)
    (by decide) (by decide) (by decide) fr
  exact ⟨hd, h.exponent.trans (by rw [size]; rfl), d, e, cubic, denom,
    h.physical.index.ready.low.trans min_key, cap, by omega, len, h.read.trans as_rows,
    sample_words h,
    (tails.denseTail 7 (by decide) (by decide)).trans (dirty m 297 (by decide) (by decide)),
    (tails.outputTail 5 (by decide) (by decide)).trans (dirty m 303 (by decide) (by decide)),
    (tails.outputTail 7 (by decide) (by decide)).trans (dirty m 305 (by decide) (by decide))⟩

/-- The best observed rows tie away from the true minimum. A zero original
rank makes the margin zero even with a positive original fraction. -/
theorem tied_run {s : Memory}
    (h : Input (adjacent 258 2 1 5) { c with n₀ := 0 } X y
      ([3,2,-2,-3,-2].map row) s) :
    let raw := [3,2,-2,-3,-2].map row
    Runs (sizedWindow 258 { c with n₀ := 0 } X y raw) selector s (ticks 2 1 5 2 4)
      (footprint (adjacent 258 2 1 5) 5 1 4 2)
      (fun v => v 41 = 2 ∧ v 203 = 0 ∧ (TrimRAM.readRows 1 v).map (fun z => z 0) = [2,-2]) := by
  let raw := [3,2,-2,-3,-2].map row
  let zero := { c with n₀ := 0 }
  have rep : Represents zero X y A t qSq :=
    ⟨representation.pos, representation.matrix, representation.target,
      representation.denom, representation.fraction⟩
  have len : (answer zero A t qSq raw).length = 2 := by decide +kernel
  have vals : (answer zero A t qSq raw).map (fun z => z 0) = [2,-2] := by decide +kernel
  have k : (distinct raw).length = 4 := by decide +kernel
  have b : DedupPayload.dataWidth raw.get = 2 := by decide +kernel
  have run := adjacent_run (base := 258) (xs := raw) (by decide) h rep
  rw [len, k, b] at run
  apply run.result
  intro v _ done
  exact ⟨done.length.trans (by rw [len]; rfl), done.physical.index.ready.input.b,
    by rw [done.read]; exact vals⟩

#print axioms min_key
#print axioms sample_cost
#print axioms signed_run
#print axioms tied_run

end Test
end CVPRelease.TabSelect
