import ExactCVP.ReleaseLayerCacheSelect

/-! # Endpoint cuts, including the zero-dimensional machine call -/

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
variable {P : Program} {s z : State}
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

/-- A rank-only reserve bound, valid for every cut. -/
def maxIncrement (m n : ℕ) := 3*((n+1)*m) + (n*n+3*n+1)

theorem increment_le (m n k : ℕ) : increment m n k ≤ maxIncrement m n := by
  have h := Nat.sub_le n k
  have b := Nat.mul_le_mul_right m (Nat.add_le_add_right h 1)
  have c := Nat.mul_le_mul h h
  unfold increment maxIncrement CacheRAM.cells
  omega

theorem columns_zero (X : Data m n) (y : Column m) : columns X y 0 = X := by
  funext j
  have off : Pick.offset 0 j = j := Fin.ext (Nat.zero_add j.val)
  funext i
  rw [columns,projected,GramCore.run,off]

theorem scale_zero (X : Data m n) (y : Column m) (D : ℤ) : scale X y D 0 = D := by
  rw [scale, GramCore.run, one_mul]

theorem current_zero (X : Data m n) (y : Column m) (D : ℤ) :
    current X y D 0 = cache D X y := by
  rw [current,columns_zero,scale_zero]
  rfl

/-- Zero offset copies every column and does not change the original common
scale. The cache is exactly the one for the original packed input. -/
theorem first_zero (l : Layout g F m n) (h : Input g F X y D 0 s.mem)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (live : s.halted = false) (here : At P s.pc (program s.pc)) :
    ∃ z, Execution P s z F X y D 0 ∧ run P (ticks m n 0) s = PMF.pure z ∧
      z.mem 180 = ↑F ∧ z.mem 181 = D ∧ z.mem 186 = ↑n ∧
      GramRAM.Packed z.mem F X y ∧
      Edge.TableAt z.mem (matrix F m n) (fun i j => X j i) ∧
      Edge.RowAt z.mem (target F m n 0) y ∧
      CacheRAM.Materialized (cacheBase F m n 0) (cache D X y) z.mem ∧
      z.mem 185 = ↑(F + maxIncrement m n) := by
  obtain ⟨z,out,all⟩ := placed l h rep full (Nat.zero_le _) live
  have x := all P here
  have p := out.ports
  refine ⟨z,x,x.paid.returned,p.cols.trans ?_,p.den.trans (scale_zero ..),p.rank,?_,?_,
    out.views.vec,?_,p.cursor.trans ?_⟩
  · simp [source]
  · have u := out.views.packed
    rw [columns_zero,show source F m 0 = F by simp [source]] at u
    exact u
  · intro i j
    have e := congrFun (congrFun (columns_zero X y) j) i
    exact (out.views.mat i j).trans e
  · rw [← current_zero X y D]; exact out.materialized
  · rw [affine,increment,maxIncrement,CacheRAM.cells,Nat.sub_zero]
    congr 1
    omega

/-- Even at rank zero the m-word target is present twice and one actual
cache cell holds the product scale. No positive ambient dimension is needed. -/
theorem rank_zero (l : Layout g F m n) (h : Input g F X y D n s.mem)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (live : s.halted = false) (here : At P s.pc (program s.pc)) :
    ∃ z, Execution P s z F X y D n ∧ run P (ticks m n n) s = PMF.pure z ∧
      z.mem 186 = 0 ∧ z.mem 181 = scale X y D n ∧ 0 < z.mem 181 ∧
      z.mem 182 = z.mem 183 ∧
      Edge.RowAt z.mem (F+n*m) (rhs X y n) ∧ Edge.RowAt z.mem (matrix F m n) (rhs X y n) ∧
      CacheRAM.Materialized (cacheBase F m n n) (current X y D n) z.mem ∧
      z.mem (cacheBase F m n n) = z.mem 181 ∧
      z.mem 185 = ↑(cacheBase F m n n + 1) ∧ z.mem 38 = 1 ∧
      CacheRAM.Stores P s (ticks m n n) (cacheBase F m n n) 0 z.mem := by
  obtain ⟨z,out,all⟩ := placed l h rep full le_rfl live
  have x := all P here
  obtain ⟨_,_,_,stores⟩ := x.split l h rep full le_rfl
  have p := out.ports
  have dst : target F m n n = matrix F m n := by simp [target,WeightJoin.targetBase]
  have den := out.materialized.den
  change z.mem (CacheRAM.denominator (cacheBase F m n n) (n-n)) = scale X y D n at den
  simp only [CacheRAM.denominator, CacheRAM.predecessors, CacheRAM.diagonals, CacheRAM.targets,
    Nat.sub_self, Nat.mul_zero, Nat.add_zero] at den
  refine ⟨z,x,x.paid.returned,p.rank.trans (by simp),p.den,?_,?_,?_,?_,out.materialized,
    den.trans p.den.symm,p.cursor.trans ?_,?_,?_⟩
  · rw [p.den]; exact (rep.at_cut full le_rfl).1
  · rw [p.mat,p.vec,dst]
  · simpa only [source,Nat.sub_self,Nat.zero_mul,Nat.add_zero] using out.views.packed.target
  · rw [← dst]; exact out.views.vec
  · simp [next,CacheRAM.cells]
  · rw [out.built.agree,out.built.gramDen]
    generalize columns X y n = U
    generalize rhs X y n = v
    exact (show ∀ (r : ℕ), r = 0 → ∀ V : Data m r, (GramCore.run V v r).denom = 1 from
      by rintro _ rfl _; rfl) _ (Nat.sub_self n) U
  · rwa [Nat.sub_self] at stores

theorem all_empty {U : Data 0 0} {v : Column 0} {B : Basis 0 0} {t₀ : Fin 0 → ℚ}
    (l : Layout g F 0 0) (h : Input g F U v D 0 s.mem) (rep : Represents U v D B t₀)
    (live : s.halted = false) (here : At P s.pc (program s.pc)) :
    ∃ z, Execution P s z F U v D 0 ∧ run P (ticks 0 0 0) s = PMF.pure z ∧
      z.mem F = D ∧ z.mem 185 = ↑(F+1) ∧ z.mem 38 = 1 := by
  have full : LinearIndependent ℚ B.col := linearIndependent_empty_type
  obtain ⟨z,x,path,_,den,_,_,_,_,_,last,cur,unit,_⟩ := rank_zero l h rep full live here
  have eq : cacheBase F 0 0 0 = F := by
    simp [cacheBase,pivots,target,WeightJoin.targetBase,matrix_eq]
  rw [eq,den,scale_zero] at last
  rw [eq] at cur
  exact ⟨z,x,path,last,cur,unit⟩

#print axioms increment_le
#print axioms current_zero
#print axioms first_zero
#print axioms rank_zero
#print axioms all_empty

end CVPRelease.LayerCache
