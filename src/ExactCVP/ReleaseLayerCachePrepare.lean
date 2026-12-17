import ExactCVP.ReleaseLayerCacheBlocks

/-! # The physical state immediately before CacheRAM.fullProgram -/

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

open WindowTable (chain)

def setupWrites := exports ∪ (reserved ∪ (advanced ∪ installed))

theorem setup_sub (F m n k : ℕ) : setupWrites ⊆ prepareWrites F m n k := by
  intro i hi
  simp only [setupWrites, exports, reserved, advanced, installed, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton] at hi
  rw [prepareWrites, mem_region]
  omega

/-- All cache inputs and both score operands coexist at a single return PC. -/
structure Ready (F : ℕ) (X : Data m n) (y : Column m) (D : ℤ) (k : ℕ)
    (u : Memory) : Prop where
  views : Views F X y k u
  ports : Ports F m n k (scale X y D k) u
  initial : CacheRAM.Initial (pivots F m n k) (source F m k) (cacheBase F m n k)
    (scale X y D k) (columns X y k) (rhs X y k) u

theorem setup_exact (r : Room W F m n k) (hk : k ≤ n)
    (x : Projected F X y D k v) (hd : bits (scale X y D k) ≤ W.width) :
    ∃ u, ExactRun W setupText v u (5+(4+(7+5))) setupWrites ∧ Ready F X y D k u := by
  have lay := (r.cache hk).1
  obtain ⟨b,put,cols,den,mat,vec,rank⟩ := export_exact r hk x hd
  have dim := (put.frame 230 (by decide)).trans x.dim
  have top : cacheBase F m n k ≤ W.hi := (Nat.le_add_right ..).trans lay.top
  obtain ⟨c,res,pivot,base⟩ := reserve_exact lay.room lay.count top vec dim rank
  obtain ⟨d,adv,cur⟩ := advance_exact lay.room lay.top base
    ((res.frame 186 (by decide)).trans rank)
  have pa := chain res adv
  have zero := ((chain put pa).frame 217 (by decide)).trans x.zero
  obtain ⟨u,last,rows,src,cnt,dest,dval⟩ := install_exact lay hd zero
    ((pa.frame 230 (by decide)).trans dim) ((pa.frame 180 (by decide)).trans cols)
    ((pa.frame 186 (by decide)).trans rank) ((adv.frame 184 (by decide)).trans base)
    ((pa.frame 181 (by decide)).trans den)
  have endRun := chain adv last
  have tail := chain res endRun
  have path := chain put tail
  have views := x.views.keep hk (u := u) (by
    intro i hi _
    apply path.frame
    have := r.high
    simp only [exports, reserved, advanced, installed, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    omega)
  exact ⟨u, path, views,
    ⟨(tail.frame 180 (by decide)).trans cols, (tail.frame 181 (by decide)).trans den,
     (tail.frame 182 (by decide)).trans mat, (tail.frame 183 (by decide)).trans vec,
     (endRun.frame 184 (by decide)).trans base, (last.frame 185 (by decide)).trans cur,
     (tail.frame 186 (by decide)).trans rank⟩,
    ⟨⟨rows, (endRun.frame 211 (by decide)).trans pivot, src, cnt, views.packed⟩, dest, dval⟩⟩

/-- An upper bound for both Gram computations, polynomial in the original
dimension, rank, packed word width and scale width. -/
def width (m n w e : ℕ) :=
  3*GramActual.field m n w + e + 3*GramActual.field m n (GramActual.field m n w)

def window (F m n k w e : ℕ) : Window :=
  ⟨265, next F m n k + n, width m n w e, by decide⟩

def inputWindow (F : ℕ) (X : Data m n) (y : Column m) (D : ℤ) (k : ℕ) :=
  window F m n k (ScaledWeights.basisBits X y) (bits D)

theorem Layout.room (l : Layout g F m n) (k w e : ℕ) : Room (window F m n k w e) F m n k :=
  ⟨l.front, Nat.le_add_left .., Nat.le_add_right ..⟩

theorem cache_wide (k : ℕ) (wide : width m n w e ≤ W.width) :
    3*GramActual.field m (n-k) (GramActual.field m n w) ≤ W.width := by
  refine le_trans ?_ wide
  unfold width
  refine le_trans ?_ (Nat.le_add_left ..)
  have h := Nat.sub_le n k
  unfold GramActual.field
  gcongr

theorem prepare_exact (l : Layout g F m n) (r : Room W F m n k)
    (h : Input g F X y D k v) (hk : k ≤ n)
    (ind : LinearIndependent ℚ (GramCore.basis X).col)
    (small : GramRAM.Small w X y) (den : bits D ≤ e) (wide : width m n w e ≤ W.width) :
    ∃ u, ExactRun W prepareText v u (prepareTicks m n k) (prepareWrites F m n k) ∧
      Ready F X y D k u := by
  unfold width at wide
  obtain ⟨b,proj,out⟩ := project_exact l r h hk ind small (by omega) (by omega)
  obtain ⟨u,last,res⟩ := setup_exact r hk out ((sizes ind small den k).2.trans (by omega))
  exact ⟨u,proj.seq (last.enlarge (setup_sub ..)),res⟩

theorem prepare_runs (l : Layout g F m n) (h : Input g F X y D k v)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col) (hk : k ≤ n) :
    Runs (inputWindow F X y D k) prepareText v (prepareTicks m n k) (prepareWrites F m n k)
      (Ready F X y D k) := by
  obtain ⟨_,path,res⟩ := prepare_exact l (l.room k (ScaledWeights.basisBits X y) (bits D))
    h hk (rep.independent full) (ScaledWeights.basis_small X y) le_rfl le_rfl
  exact path.runs res

#print axioms setup_exact
#print axioms cache_wide
#print axioms prepare_exact
#print axioms prepare_runs

end CVPRelease.LayerCache
