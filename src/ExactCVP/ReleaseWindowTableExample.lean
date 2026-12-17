import ExactCVP.ReleaseWindowTableJoin

/-! # A relocated example with a changed basis and dirty scratch -/

namespace CVPRelease.WindowTable

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (projected scale)
open Spec (Basis Coeff)
open WeightJoin (targetBase rowBase scoreBase precision)

namespace Boundary

open LinftySVP.Algorithm (init)
open ScaledWeights.Boundary (X y after rep rank different arrays)
open WeightJoin.Boundary (rows target pos)

/-- The ordered children precede the resident basis. Neither block abuts
the cursor. All cells outside these updates are arbitrary. -/
noncomputable def resident (v : Memory) : Memory :=
  let a := (((v.update 260 (-2)).update 261 1).update 262 4).update 263 1
  let b := (((a.update 280 2).update 281 0).update 282 0).update 283 4
  (b.update 284 4).update 285 4

noncomputable def dirty (v : Memory) : Memory :=
  let a := (((resident v).update 256 (-9)).update 214 (-3)).update 234 2
  let b := (((a.update 300 88).update 307 (-7)).update 309 0).update 313 (-8)
  ((b.update 314 (-101)).update 326 43).update 333 1

noncomputable def start (v : Memory) : Memory :=
  let a := (((dirty v).update 210 2).update 211 300).update 212 280
  let b := (((a.update 216 2).update 217 1).update 233 4).update 243 4
  (((b.update 244 260).update 245 1).update 56 (-27)).update 57 (-21)

theorem value (v : Memory) : variance (start v) = WeightJoin.Boundary.variance := by
  have x : start v 56 = -27 := by simp [start,Finsupp.update_apply]
  have y' : start v 57 = -21 := by simp [start]
  rw [variance, x, y']
  rw [← Rat.num_div_den WeightJoin.Boundary.variance]
  norm_num [WeightJoin.Boundary.variance]

theorem packed (v : Memory) : GramRAM.Packed (start v) 280 X y := by
  rw [GramRAM.packed_iff]
  constructor
  · intro j i
    change Fin 2 at j
    fin_cases j <;> fin_cases i <;>
      norm_num [start,dirty,resident,Finsupp.update_apply] <;> decide
  · intro i
    fin_cases i <;> norm_num [start,dirty,resident,Finsupp.update_apply] <;> decide

theorem input (v : Memory) : Input 280 260 300 X y 4 1 rows 1 (start v) := by
  refine ⟨⟨⟨?_,?_,?_,?_,packed v⟩,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try solve | simp [start,Finsupp.update_apply,rows]
  intro i j
  change Fin 4 at i
  change Fin 1 at j
  fin_cases i <;> fin_cases j <;>
    norm_num [start,dirty,resident,Finsupp.update_apply,rows] <;> rfl

theorem layout : Layout 280 260 300 2 (15*0+2) 1 rows.length :=
  ⟨by decide, by decide, by decide, by decide⟩

def caller : Program := .const 20 0 :: joinedProgram 1
noncomputable def initial (v : Memory) : State := {init (start v) with pc := 1}

theorem code (v : Memory) :
    At caller (initial v).pc (joinedProgram (initial v).pc) := by
  change At caller 1 (joinedProgram 1)
  intro i _
  rw [Nat.add_comm]
  rfl

/-- The live breakpoint between the programs contains the denominator 16,
the reduced variance 9/7 and precision 7, with rank 2 and original rank 1. -/
theorem breakpoint (v : Memory) :
    ∃ z j, run caller j (initial v) = PMF.pure z ∧ z.pc = 192 ∧ z.halted = false ∧
      At caller z.pc (WeightJoin.program z.pc) ∧
      z.mem 230 = 2 ∧ z.mem 231 = 1 ∧ z.mem 232 = 306 ∧ z.mem 233 = 4 ∧
      z.mem 234 = 16 ∧ z.mem 235 = 7 ∧ z.mem 217 = 9 ∧ z.mem 218 = 7 ∧ z.mem 239 = 314 ∧
      z.mem 306 = 0 ∧ z.mem 307 = 16 ∧ z.mem 308 = 0 ∧ z.mem 309 = 16 ∧
      z.mem 310 = -2 ∧ z.mem 311 = 1 ∧ z.mem 312 = 4 ∧ z.mem 313 = 1 ∧
      z.mem 314 = -101 ∧ z.mem 299 = v 299 := by
  obtain ⟨front,back⟩ := calls (code v)
  obtain ⟨z,j,out,all⟩ := placed (s := initial v) layout (input v) rep rank (by decide) rfl
  have pay := (all caller front).paid
  have pc : z.pc = 192 := pay.pc
  have h := out.entry.header
  have eq : variance (initial v).mem = WeightJoin.Boundary.variance := value v
  have old (i : ℕ) (outside : 256 < i ∧ (i < 300 ∨ 314 ≤ i)) : z.mem i = start v i := by
    apply pay.frame
    rw [mem_writes]
    change ¬ ((20 ≤ i ∧ i < 240) ∨ i = 256 ∨ 300 ≤ i ∧ i < 314)
    omega
  obtain ⟨a,b,c,d⟩ := arrays
  refine ⟨z,j,pay.returned,pc,pay.live,by rw [pc]; exact back,
    h.rows,h.stride,h.base,h.count,h.scale.trans different.2.2.1,h.precision,
    h.num.trans (by rw [eq]; rfl),h.den.trans (by rw [eq]; rfl),out.cursor,
    (out.entry.matrix 0 0).trans a,(out.entry.matrix 1 0).trans b,(out.entry.target 0).trans c,
    (out.entry.target 1).trans d,out.entry.children (0 : Fin 4) 0,out.entry.children (1 : Fin 4) 0,
    out.entry.children (2 : Fin 4) 0,out.entry.children (3 : Fin 4) 0,
    (old 314 (by decide)).trans ?_,(old 299 (by decide)).trans ?_⟩
  all_goals simp [start,dirty,resident,Finsupp.update_apply]

#print axioms caller
#print axioms value
#print axioms packed
#print axioms input
#print axioms breakpoint

end Boundary

end CVPRelease.WindowTable
