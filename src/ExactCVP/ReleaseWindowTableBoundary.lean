import ExactCVP.ReleaseWindowTableExample

/-! # Cut endpoints and repeated children in a complete execution -/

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

open WeightJoin (weights sums)
open WeightJoin.Boundary (rows target pos)
open ScaledWeights.Boundary (X y after rep rank different numerators reference)

/-- Run the same relocated image through the weight and cumulative tables.
Both occurrences of the minimizer receive weight 128. -/
theorem dirty_execution (v : Memory) :
    ∃ z j, run caller j (initial v) = PMF.pure z ∧ z.pc = 453 ∧ z.halted = false ∧
      z.mem 234 = 16 ∧ z.mem 224 = 310 ∧ z.mem 223 = 330 ∧
      z.mem 314 = 2304 ∧ z.mem 315 = 0 ∧ z.mem 316 = 2304 ∧ z.mem 317 = 0 ∧
      z.mem 318 = 2304 ∧ z.mem 319 = 256 ∧ z.mem 320 = 0 ∧ z.mem 321 = 256 ∧
      z.mem 326 = 0 ∧ z.mem 327 = 128 ∧ z.mem 328 = 0 ∧ z.mem 329 = 128 ∧
      z.mem 330 = 0 ∧ z.mem 331 = 128 ∧ z.mem 332 = 128 ∧ z.mem 333 = 256 ∧
      z.mem 25 = 256 ∧ z.time ≤ (initial v).time + combinedFee 300 X y 4 1 rows 1 (initial v) ∧
      ∀ i ≤ j, ∀ b ∈ (run caller i (initial v)).support,
        GramRAM.Packed b.mem 280 X y ∧ Edge.TableAt b.mem 260 rows.get ∧ b.mem 334 = v 334 := by
  have eq : variance (initial v).mem = WeightJoin.Boundary.variance := value v
  have hq : 0 < variance (initial v).mem := by rw [eq]; decide
  obtain ⟨z,j,_,built,law,pc,live,time,during,_⟩ :=
    joined_placed (s := initial v) layout (input v) rep rank (by decide) pos hq rfl (code v)
  have out := built.series (ScaledWeights.at_cut rep rank (by decide)) hq
  have f0 := built.fields (0 : Fin 4)
  have f1 := built.fields (1 : Fin 4)
  have f2 := built.fields (2 : Fin 4)
  have f3 := built.fields (3 : Fin 4)
  obtain ⟨n0,n1,n2,n3⟩ := numerators
  simp only [n0,n1,n2,n3,different.2.2.1] at f0 f1 f2 f3
  have tab := out.shared
  rw [eq, reference] at tab
  have tab4 : WeightJoin.Shared 314 7 WeightJoin.Boundary.table z.mem := tab
  have cells := tab4.sum
  rw [WeightJoin.Boundary.list_eq] at cells
  obtain ⟨a,b,c,d⟩ := WeightJoin.Boundary.lookup_eq
  refine ⟨z,j,law,pc,live,built.entry.header.scale.trans different.2.2.1,built.rowPtr,
    built.built.address,f0.1,f1.1,f2.1,f3.1,f0.2.1,f0.2.2,f1.2.1,f1.2.2,
    (tab4.weight 0).trans (by rw [a]; rfl), (tab4.weight 1).trans (by rw [b]; rfl),
    (tab4.weight 2).trans (by rw [c]; rfl), (tab4.weight 3).trans (by rw [d]; rfl),
    cells 0,cells 1,cells 2,cells 3,tab.last.symm.trans (cells 3),time,?_⟩
  intro i hi u hu
  obtain ⟨orig,data,fr⟩ := during i hi u hu
  refine ⟨orig,data,(fr 334 (by rw [mem_joined]; decide)).trans ?_⟩
  change start v 334 = v 334
  simp [start,dirty,resident,Finsupp.update_apply]

variable {a c f m n n₀ : ℕ} {v : Memory} {U : Data m n} {t : Fin m → ℚ}
    {A : Basis m n} {rhs : Column m} {D : ℤ}

/-- With no pivots, transpose all columns and copy the unmodified target. -/
theorem zero_cut {zs : List (Coeff (n-0))} (l : Layout a c f m n 0 zs.length)
    (input : Input a c f U rhs D 0 zs n₀ v)
    (h : GramRebase.Represents U rhs D A t) (full : LinearIndependent ℚ A.col) :
    Runs (inputWindow f U rhs D 0 zs n₀ v) text v (ticks m n 0 zs.length (rawBits v))
      (writes f m n 0 zs.length) (fun u =>
        u 231 = ↑n ∧ u 234 = D ∧ Edge.TableAt u (base f m n) (fun i j => U j i) ∧
        Edge.RowAt u (base f m n + m*n) rhs ∧
        Edge.TableAt u (base f m n + m*n + m) zs.get) := by
  apply (of_input l input h full (Nat.zero_le _)).result
  intro u _ out
  refine ⟨out.entry.header.stride, out.entry.header.scale.trans ?_, ?_,
    out.entry.target, out.entry.children⟩
  · rw [scale, GramCore.run, one_mul]
  · intro i j
    have off : Pick.offset 0 j = j := Fin.ext (Nat.zero_add j.val)
    exact (out.entry.matrix i j).trans (by rw [projected, GramCore.run, off])

/-- No child or matrix words exist at a full cut. The entire m-word
target is still read, and the repeated empty IDs each get full mass. -/
theorem full_cut {zs : List (Coeff (n-n))} (l : Layout a c f m n n zs.length)
    (input : Input a c f U rhs D n zs n₀ v) (h : GramRebase.Represents U rhs D A t)
    (full : LinearIndependent ℚ A.col) (ne : 0 < zs.length) (hq : 0 < variance v) :
    let N := zs.length
    let b := precision N n₀
    let o := base f m n + m
    Runs (combinedWindow f U rhs D n zs n₀ v) joined v
      (joinedTicks m n n N n₀ (rawBits v)) (joinedWrites f m n n N) (fun u =>
        u 231 = 0 ∧ u 224 = ↑o ∧ Edge.RowAt u (base f m n) (GramCore.run U rhs n).target ∧
        u 25 = (N : ℤ)*2^b ∧ ∀ i : Fin N, u (weights o N+i.val) = (2 : ℤ)^b ∧
          u (sums o N+i.val) = ((i.val+1 : ℕ) : ℤ)*2^b) := by
  intro N b o
  apply (joined_runs l input h full le_rfl ne hq (ScaledWeights.basis_small U rhs)
    le_rfl (WeightJoin.table_bound _ le_rfl) le_rfl).result
  intro u _ out
  have same (i j : Fin zs.length) : zs.get i = zs.get j := by
    funext x
    have := x.isLt
    omega
  obtain ⟨cells,total⟩ := ScaledWeights.Boundary.tied out hq (fun i j => by rw [same i j])
  have row : rowBase (base f m n) m (n-n) = o := by simp [rowBase,targetBase,o]
  have addr : scoreBase (base f m n) m (n-n) N = o := by rw [scoreBase,row,Nat.sub_self,Nat.mul_zero,Nat.add_zero]
  refine ⟨out.entry.header.stride.trans (by simp),out.rowPtr.trans (by rw [row]),?_,total,?_⟩
  · simpa only [targetBase,Nat.sub_self,Nat.mul_zero,Nat.add_zero] using out.entry.target
  · rw [← addr]
    exact cells

#print axioms dirty_execution
#print axioms zero_cut
#print axioms full_cut

end Boundary

end CVPRelease.WindowTable
