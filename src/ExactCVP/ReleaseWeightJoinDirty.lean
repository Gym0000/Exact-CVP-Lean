import ExactCVP.ReleaseWeightJoinExample

/-! # A live call at PC one with stale scores, pairs, minimum, weights and totals -/

namespace CVPRelease.WeightJoin

open LinftySVP.Algorithm (Memory bits addressBits State Program Instr run instructionCost space init)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open WeighAll (Fraction)
open Spec (Basis Coeff)

namespace Boundary

/-- The remaining cells of the test memory are arbitrary caller data. -/
noncomputable def dirty (u : Memory) : Memory :=
  let a := (((u.update 25 (-9)).update 215 (-31)).update 216 0).update 256 (-2)
  let b := (((a.update 266 (-5)).update 270 (-7)).update 271 0).update 278 (-11)
  (b.update 282 (-13)).update 285 (-17)

noncomputable def data (u : Memory) : Memory :=
  let a := ((((dirty u).update 258 0).update 259 4).update 260 0).update 261 4
  (((a.update 262 (-2)).update 263 1).update 264 4).update 265 1

noncomputable def start (u : Memory) : Memory :=
  let a := ((((data u).update 230 2).update 231 1).update 232 258).update 233 4
  (((a.update 234 4).update 235 7).update 217 9).update 218 7

theorem start_input (u : Memory) : Input 258 matrix target 1 rows variance 7 (start u) := by
  obtain ⟨scale, a, b, c, d⟩ := projected
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [start, Finsupp.update_apply]
  · simp [start, Finsupp.update_apply]
  · simp [start, Finsupp.update_apply]
  · simp [start, Finsupp.update_apply, rows]
  · simp [start, Finsupp.update_apply, scale]
  · simp [start, Finsupp.update_apply]
  · simp [start, Finsupp.update_apply, variance]
  · simp [start, Finsupp.update_apply, variance]
  · intro i j
    change Fin 1 at j
    fin_cases i <;> fin_cases j <;> norm_num [start, data, Finsupp.update_apply, a, b]
  · intro i
    fin_cases i <;> norm_num [start, data, Finsupp.update_apply, targetBase, c, d]
  · intro i j
    change Fin 4 at i
    change Fin 1 at j
    fin_cases i <;> fin_cases j <;>
      norm_num [start, data, Finsupp.update_apply, rowBase, targetBase, rows]
    all_goals rfl

def caller : Program := .const 20 0 :: program 1

noncomputable def initial (u : Memory) : State := {init (start u) with pc := 1}

theorem code (u : Memory) : At caller (initial u).pc (program (initial u).pc) := by
  change At caller 1 (program 1)
  intro i _
  rw [Nat.add_comm]
  rfl

theorem pair_cells {s : Memory} (out : SeriesResult 258 matrix target 1 rows pos variance 1 s) :
    s 266 = 144 ∧ s 267 = 0 ∧ s 268 = 144 ∧ s 269 = 0 ∧
    s 270 = 144 ∧ s 271 = 16 ∧ s 272 = 0 ∧ s 273 = 16 ∧
    s 274 = 144 ∧ s 275 = 16 ∧ s 276 = 0 ∧ s 277 = 16 := by
  obtain ⟨a,b,c,d⟩ := raw_values
  have fields := out.physical.fields rank (by decide)
  have f0 := fields (0 : Fin 4)
  have f1 := fields (1 : Fin 4)
  have f2 := fields (2 : Fin 4)
  have f3 := fields (3 : Fin 4)
  simp only [projected.1, a, b, c, d] at f0 f1 f2 f3
  exact ⟨f0.1, f1.1, f2.1, f3.1, f0.2.1, f0.2.2, f1.2.1, f1.2.2,
    f2.2.1, f2.2.2, f3.2.1, f3.2.2⟩

theorem prefix_cells {s : Memory} (out : SeriesResult 258 matrix target 1 rows pos variance 1 s) :
    s 278 = 0 ∧ s 279 = 128 ∧ s 280 = 0 ∧ s 281 = 128 ∧
    s 282 = 0 ∧ s 283 = 128 ∧ s 284 = 128 ∧ s 285 = 256 ∧ s 25 = 256 := by
  obtain ⟨a,b,c,d⟩ := lookup_eq
  have h : Shared 266 7 table s := out.shared
  have cells := h.sum
  rw [list_eq] at cells
  exact ⟨(h.weight 0).trans (by rw [a]; rfl), (h.weight 1).trans (by rw [b]; rfl),
    (h.weight 2).trans (by rw [c]; rfl), (h.weight 3).trans (by rw [d]; rfl),
    cells 0, cells 1, cells 2, cells 3, h.last.symm.trans (cells 3)⟩

theorem dirty_execution (u : Memory) :
    ∃ (z : State) (j : ℕ), j ≤ 8281 ∧ run caller j (initial u) = PMF.pure z ∧
      z.pc = 262 ∧ z.halted = false ∧ z.mem 224 = 262 ∧ z.mem 223 = 282 ∧
      z.mem 266 = 144 ∧ z.mem 270 = 144 ∧ z.mem 271 = 16 ∧ z.mem 273 = 16 ∧
      z.mem 278 = 0 ∧ z.mem 279 = 128 ∧ z.mem 280 = 0 ∧ z.mem 281 = 128 ∧
      z.mem 282 = 0 ∧ z.mem 283 = 128 ∧ z.mem 284 = 128 ∧ z.mem 285 = 256 ∧
      z.mem 25 = 256 ∧ z.time ≤ (initial u).time + budget 258 2 1 4 3 3 4 7 1 ∧
      ∀ i ≤ j, ∀ v ∈ (run caller i (initial u)).support,
        v.mem 234 = 4 ∧ v.mem 262 = -2 ∧ v.mem 265 = 1 ∧ v.mem 286 = u 286 := by
  obtain ⟨z, j, x⟩ := series_placed (s := initial u) (n := 1) (k := 1) rank (by decide)
    pos (by decide : 0 < variance) (by decide : 258 ≤ 258) fits (start_input u) rfl (code u)
  have out := x.call.result
  obtain ⟨raw, _, _, _, first, den, _, den', _⟩ := pair_cells out
  obtain ⟨a,b,c,d,e,f,g,h,total⟩ := prefix_cells out
  refine ⟨z, j, x.count, x.returned, x.pc, x.call.live, out.physical.rowPtr,
    out.physical.built.address, raw, first, den, den', a,b,c,d,e,f,g,h,total,x.time, ?_⟩
  intro i hi v hv
  obtain ⟨fr, entry⟩ := x.during hi hv
  refine ⟨entry.header.scale.trans projected.1, entry.children (0 : Fin 4) 0,
    entry.children (3 : Fin 4) 0, (high_frame fr 286 (by decide) (Or.inr le_rfl)).trans ?_⟩
  change start u 286 = u 286
  simp [start, data, dirty, Finsupp.update_apply]

end Boundary

#print axioms Boundary.caller
#print axioms Boundary.code
#print axioms Boundary.start_input
#print axioms Boundary.pair_cells
#print axioms Boundary.prefix_cells
#print axioms Boundary.dirty_execution
end CVPRelease.WeightJoin
