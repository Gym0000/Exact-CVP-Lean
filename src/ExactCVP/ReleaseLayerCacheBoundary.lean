import ExactCVP.ReleaseLayerCacheEndpoints

/-! # A signed rectangular example under relocation and dirty scratch -/

namespace CVPRelease.LayerCache

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (projected scale cache Represents)
open Spec (Basis Coeff)
open RationalChart (projectOff)
open Edge (ExactRun)

variable {W : Window} {v u : Memory} {g F m n k w e : ℕ}
    {X : Data m n} {y : Column m} {D : ℤ} {A : Basis m n} {t : Fin m → ℚ}

namespace Boundary

open LinftySVP.Algorithm (init)

/-- Integer data scaled by two. The last target coordinate lies outside
the span and remains nonzero after the full cut. -/
def cols : Data 3 2 := ![![2,0,0], ![4,-6,0]]
def vec : Column 3 := ![8,10,-14]
def basis : Basis 3 2 := Matrix.of ![![1,2], ![0,-3], ![0,0]]
def point : Fin 3 → ℚ := ![4,5,-7]

theorem rep : Represents cols vec 2 basis point := by
  refine ⟨by decide,fun j => ?_,?_⟩
  · rw [GramCore.basis_col,GramCore.cast_eq]
    funext i
    fin_cases j <;> fin_cases i <;> norm_num [cols,basis,Matrix.col_apply]
  · rw [GramCore.cast_eq]
    funext i
    fin_cases i <;> norm_num [point,vec]

theorem full : LinearIndependent ℚ basis.col := by
  rw [Fintype.linearIndependent_iff]
  intro f eq j
  have x := congrFun eq 0
  have y := congrFun eq 1
  norm_num [Fin.sum_univ_two, Matrix.col_apply, basis] at x y
  fin_cases j <;> simp <;> linarith

noncomputable def start (v : Memory) (k : ℕ) : Memory :=
  let a := ((v.update 265 2).update 266 0).update 267 0
  let b := ((a.update 268 4).update 269 (-6)).update 270 0
  let c := ((b.update 271 8).update 272 10).update 273 (-14)
  let d := ((c.update 160 3).update 161 2).update 162 265
  ((d.update 163 2).update 164 300).update 170 k

theorem input (v : Memory) (k : ℕ) : Input 265 300 cols vec 2 k (start v k) := by
  refine ⟨?_,?_,?_,?_,?_,?_,GramRAM.packed_iff.mpr ⟨?_,?_⟩⟩
  all_goals try solve | simp [start,Finsupp.update_apply]
  · intro j i
    fin_cases j <;> fin_cases i <;> norm_num [start,Finsupp.update_apply,cols]
  · intro i
    fin_cases i <;> norm_num [start,Finsupp.update_apply,vec]

theorem layout : Layout 265 300 3 2 := ⟨by decide,by decide⟩

def host : Program := .const 20 1 :: program 1
noncomputable def initial (v : Memory) (k : ℕ) : State := {init (start v k) with pc := 1}

theorem code (v : Memory) (k : ℕ) :
    At host (initial v k).pc (program (initial v k).pc) := by
  change At host 1 (program 1)
  intro i _
  rw [Nat.add_comm]
  rfl

theorem example_run (v : Memory) (hk : k ≤ 2) :
    ∃ z, Execution host (initial v k) z 300 cols vec 2 k := by
  obtain ⟨z,_,go⟩ := placed (s := initial v k) layout (input v k) rep full hk rfl
  exact ⟨z,go host (code v k)⟩

/-- Both packed and row-major copies include the final negative target
word. The cache uses -24 and 40, so its target product is -960. -/
theorem signed_suffix (v : Memory) :
    ∃ z, run host 736 (initial v 1) = PMF.pure z ∧ z.pc = 317 ∧ z.halted = false ∧
      WordsAt z.mem 180 [303,8,309,312,321,326,1] ∧
      WordsAt z.mem 303 [0,-24,0,0,40,-56] ∧
      WordsAt z.mem 309 [0,-24,0,0,40,-56] ∧
      WordsAt z.mem 321 [576,-960,576,1,8] ∧
      z.mem 299 = v 299 ∧ z.mem 326 = v 326 ∧
      z.time ≤ (initial v 1).time + price 300 cols vec 2 1 := by
  obtain ⟨z,x⟩ := example_run v (by decide : 1 ≤ 2)
  have p := x.result.ports
  have o := x.result.views
  have c := x.result.materialized
  have earlier := preserved layout (input v 1) (stop := next 300 3 2 1)
    (by decide) (show SameOutside (writes 300 3 2 1) (start v 1) z.mem from x.paid.frame)
  refine ⟨z,x.paid.returned,x.paid.pc,x.paid.live,?_,?_,?_,?_,
    (earlier.prior 299 (by decide) (by decide)).trans ?_,(earlier.tail 326 (by decide)).trans ?_,
    x.paid.cost⟩
  · simp only [wordsAt_cons,wordsAt_nil,and_true]
    exact ⟨p.cols,p.den,p.mat,p.vec,p.dest,p.cursor,p.rank⟩
  · simp only [wordsAt_cons,wordsAt_nil,and_true]
    exact ⟨o.packed.col 0 0,o.packed.col 0 1,o.packed.col 0 2,
      o.packed.target 0,o.packed.target 1,o.packed.target 2⟩
  · simp only [wordsAt_cons,wordsAt_nil,and_true]
    exact ⟨o.mat 0 0,o.mat 1 0,o.mat 2 0,o.vec 0,o.vec 1,o.vec 2⟩
  · simp only [wordsAt_cons,wordsAt_nil,and_true]
    exact ⟨c.entries 0 0,c.target 0,c.diag 0,c.prev 0,c.den⟩
  all_goals simp [start,Finsupp.update_apply]

theorem last_target (v : Memory) :
    ∃ z, run host 579 (initial v 2) = PMF.pure z ∧
      WordsAt z.mem 180 [306,288,309,309,315,316,0] ∧
      WordsAt z.mem 306 [0,0,-2016] ∧ WordsAt z.mem 309 [0,0,-2016] ∧
      z.mem 315 = 288 ∧ z.mem 316 = v 316 := by
  obtain ⟨z,x⟩ := example_run v (le_refl 2)
  have p := x.result.ports
  have o := x.result.views
  have c := x.result.materialized
  refine ⟨z,x.paid.returned,?_,?_,?_,c.den,(x.paid.frame 316 ?_).trans ?_⟩
  · simp only [wordsAt_cons,wordsAt_nil,and_true]
    exact ⟨p.cols,p.den,p.mat,p.vec,p.dest,p.cursor,p.rank⟩
  · simp only [wordsAt_cons,wordsAt_nil,and_true]
    exact ⟨o.packed.target 0,o.packed.target 1,o.packed.target 2⟩
  · simp only [wordsAt_cons,wordsAt_nil,and_true]
    exact ⟨o.vec 0,o.vec 1,o.vec 2⟩
  · rw [writes,mem_region]; decide
  · change start v 2 316 = v 316
    simp [start,Finsupp.update_apply]

theorem zero_offset (v : Memory) :
    ∃ z, run host 979 (initial v 0) = PMF.pure z ∧
      WordsAt z.mem 180 [300,2,309,315,327,338,2] ∧
      WordsAt z.mem 309 [2,4,0,-6,0,0,8,10,-14] ∧
      CacheRAM.Materialized 327 (cache 2 cols vec) z.mem := by
  obtain ⟨z,x⟩ := example_run v (Nat.zero_le 2)
  have p := x.result.ports
  have o := x.result.views
  refine ⟨z,x.paid.returned,?_,?_,?_⟩
  · simp only [wordsAt_cons,wordsAt_nil,and_true]
    exact ⟨p.cols,p.den,p.mat,p.vec,p.dest,p.cursor,p.rank⟩
  · simp only [wordsAt_cons,wordsAt_nil,and_true]
    exact ⟨o.mat 0 0,o.mat 0 1,o.mat 1 0,o.mat 1 1,o.mat 2 0,o.mat 2 1,
      o.vec 0,o.vec 1,o.vec 2⟩
  · rw [← current_zero cols vec 2]
    exact x.result.materialized

#print axioms host
#print axioms rep
#print axioms full
#print axioms input
#print axioms signed_suffix
#print axioms last_target
#print axioms zero_offset

end Boundary

end CVPRelease.LayerCache
