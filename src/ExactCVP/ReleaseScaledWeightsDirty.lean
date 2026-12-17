import ExactCVP.ReleaseScaledWeightsExample

/-!
# Execution at PC one over arbitrary old memory

Keep the stale pair, numerator, weight, sum and scratch words of the
WeightJoin fixture. Only the two projected 16s and the scale are changed.
-/

namespace CVPRelease.ScaledWeights.Boundary

open LinftySVP.Algorithm (Memory State run init)
open LinftySVP.Algorithm.Structured (At)
open WeightJoin.Boundary (target rows variance pos caller)
open WeightJoin (program)
open GramRebase (projected scale)

noncomputable def start (u : Memory) : Memory :=
  (((WeightJoin.Boundary.start u).update 259 16).update 261 16).update 234 16

noncomputable def initial (u : Memory) : State := {init (start u) with pc := 1}

theorem input (u : Memory) : Input 258 X y 4 1 rows variance 7 (start u) := by
  have old := WeightJoin.Boundary.start_input u
  obtain ⟨a,b,c,d⟩ := arrays
  have hd := old.header
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa [start, Finsupp.update_apply] using hd.rows
  · simpa [start, Finsupp.update_apply] using hd.stride
  · simpa [start, Finsupp.update_apply] using hd.base
  · simpa [start, Finsupp.update_apply] using hd.count
  · simp [start, different.2.2.1]
  · simpa [start, Finsupp.update_apply] using hd.precision
  · simpa [start, Finsupp.update_apply] using hd.num
  · simpa [start, Finsupp.update_apply] using hd.den
  · intro i j
    change Fin 1 at j
    fin_cases i <;> fin_cases j <;> norm_num [start, Finsupp.update_apply, a, b]
    exact (old.matrix 0 0).trans WeightJoin.Boundary.projected.2.1
  · intro i
    fin_cases i <;> norm_num [start, Finsupp.update_apply, WeightJoin.targetBase, c, d]
    exact (old.target 0).trans WeightJoin.Boundary.projected.2.2.2.1
  · intro i j
    have low : 262 ≤ WeightJoin.rowBase 258 2 (15*0+2-1) := by decide
    simp only [start, Finsupp.update_apply, ite_eq_right (by omega :
      WeightJoin.rowBase 258 2 (15*0+2-1)+i.val*(15*0+2-1)+j.val ≠ 234)]
    split_ifs <;> first | exact old.children i j | omega

theorem dirty_execution (u : Memory) :
    ∃ (z : State) (j : ℕ), j ≤ 8281 ∧ run caller j (initial u) = PMF.pure z ∧
      z.pc = 262 ∧ z.halted = false ∧ z.mem 224 = 262 ∧ z.mem 223 = 282 ∧
      z.mem 266 = 2304 ∧ z.mem 267 = 0 ∧ z.mem 268 = 2304 ∧ z.mem 269 = 0 ∧
      z.mem 270 = 2304 ∧ z.mem 271 = 256 ∧ z.mem 272 = 0 ∧ z.mem 273 = 256 ∧
      z.mem 274 = 2304 ∧ z.mem 275 = 256 ∧ z.mem 276 = 0 ∧ z.mem 277 = 256 ∧
      z.mem 278 = 0 ∧ z.mem 279 = 128 ∧ z.mem 280 = 0 ∧ z.mem 281 = 128 ∧
      z.mem 282 = 0 ∧ z.mem 283 = 128 ∧ z.mem 284 = 128 ∧ z.mem 285 = 256 ∧
      z.mem 25 = 256 ∧ z.time ≤ (initial u).time + WeightJoin.budget 258 2 1 4 5 5 4 7 1 ∧
      ∀ i ≤ j, ∀ v ∈ (run caller i (initial u)).support, v.mem 234 = 16 ∧
        v.mem 259 = 16 ∧ v.mem 261 = 16 ∧ v.mem 262 = -2 ∧ v.mem 265 = 1 ∧
        v.mem 286 = u 286 := by
  have code : At caller (initial u).pc (program (initial u).pc) := WeightJoin.Boundary.code u
  obtain ⟨z, j, x⟩ := series_placed (s := initial u) (n := 1) (xs := rows)
    (at_cut rep rank (by decide : 1 ≤ 15*0+2)) pos (by decide : 0 < variance)
    (by decide : 258 ≤ 258) fits (input u) rfl code
  have out := x.call.result
  have f0 := out.physical.fields (0 : Fin 4)
  have f1 := out.physical.fields (1 : Fin 4)
  have f2 := out.physical.fields (2 : Fin 4)
  have f3 := out.physical.fields (3 : Fin 4)
  obtain ⟨n0,n1,n2,n3⟩ := numerators
  simp only [n0,n1,n2,n3,different.2.2.1] at f0 f1 f2 f3
  have tab := out.shared
  rw [reference] at tab
  have tab4 : WeightJoin.Shared 266 7 WeightJoin.Boundary.table z.mem := tab
  have cells := tab4.sum
  rw [WeightJoin.Boundary.list_eq] at cells
  obtain ⟨a,b,c,d⟩ := WeightJoin.Boundary.lookup_eq
  refine ⟨z, j, x.count, x.returned, x.pc, x.call.live, out.physical.rowPtr,
    out.physical.built.address, f0.1, f1.1, f2.1, f3.1, f0.2.1, f0.2.2, f1.2.1, f1.2.2,
    f2.2.1, f2.2.2, f3.2.1, f3.2.2, (tab4.weight 0).trans (by rw [a]; rfl),
    (tab4.weight 1).trans (by rw [b]; rfl), (tab4.weight 2).trans (by rw [c]; rfl),
    (tab4.weight 3).trans (by rw [d]; rfl), cells 0, cells 1, cells 2, cells 3,
    tab.last.symm.trans (cells 3), x.time, ?_⟩
  intro i hi v hv
  obtain ⟨fr, entry⟩ := x.during hi hv
  refine ⟨entry.header.scale.trans different.2.2.1, (entry.matrix 1 0).trans arrays.2.1,
    (entry.target 1).trans arrays.2.2.2, entry.children (0 : Fin 4) 0,
    entry.children (3 : Fin 4) 0, (WeightJoin.high_frame fr 286 (by decide) (Or.inr le_rfl)).trans ?_⟩
  change start u 286 = u 286
  simp [start, WeightJoin.Boundary.start, WeightJoin.Boundary.data,
    WeightJoin.Boundary.dirty, Finsupp.update_apply]

#print axioms input
#print axioms dirty_execution

end CVPRelease.ScaledWeights.Boundary
