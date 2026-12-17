import ExactCVP.ReleaseLayerCacheCode

/-! # Contiguous allocation and the common scale at the cut -/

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


theorem Layout.front (l : Layout g F m n) : 265 ≤ F :=
  l.high.trans ((Nat.le_add_right ..).trans l.stop)

theorem matrix_eq (F m n : ℕ) : matrix F m n = F + (n+1)*m := by
  rw [matrix, WindowTable.base, Nat.succ_mul, Nat.add_assoc]

theorem suffix_end (F m : ℕ) (hk : k ≤ n) :
    source F m k + (n-k+1)*m = matrix F m n := by
  rw [matrix_eq, source, Nat.add_assoc, ← Nat.add_mul, ← Nat.add_assoc, Nat.add_sub_of_le hk]

theorem pivot_end (F m n k : ℕ) :
    pivots F m n k + (n-k+1)*m = cacheBase F m n k := by
  rw [cacheBase, Nat.succ_mul, Nat.mul_comm (n-k), Nat.add_assoc]

/-- The increment is independent of both the incoming address and all data. -/
def increment (m n k : ℕ) :=
  (n+1)*m + 2*((n-k+1)*m) + CacheRAM.cells (n-k)

theorem affine (F m n k : ℕ) : next F m n k = F + increment m n k := by
  rw [next, ← pivot_end, pivots, target, WeightJoin.targetBase, matrix_eq, increment,
    Nat.succ_mul (n-k), Nat.mul_comm (n-k)]
  omega

theorem order (F m n k : ℕ) :
    F ≤ matrix F m n ∧ matrix F m n ≤ target F m n k ∧
    target F m n k ≤ pivots F m n k ∧ pivots F m n k ≤ cacheBase F m n k ∧
    cacheBase F m n k < next F m n k := by
  unfold next cacheBase pivots target WeightJoin.targetBase CacheRAM.cells
  rw [matrix_eq]
  omega

/-- Only the upper address and width of the analysis window matter. -/
structure Room (W : Window) (F m n k : ℕ) : Prop where
  high : 265 ≤ F
  count : n ≤ W.hi
  top : next F m n k ≤ W.hi

theorem Room.gram (r : Room W F m n k) (l : Layout g F m n) : GramRAM.GramLayout W F g m n := by
  obtain ⟨_,b,c,d,f⟩ := order F m n k
  have a := l.high
  have e := l.stop
  have z := r.top
  have p : F + (n+1)*m ≤ W.hi := by rw [← matrix_eq]; omega
  refine ⟨by omega, by omega, p, by omega, r.count, Finset.disjoint_left.mpr ?_⟩
  intro i hi hj
  rw [mem_rg] at hi hj
  omega

theorem Room.cache (r : Room W F m n k) (hk : k ≤ n) :
    CacheRAM.Layout W (pivots F m n k) (source F m k) (cacheBase F m n k) m (n-k) ∧
    Disjoint (rg (source F m k) ((n-k+1)*m)) (rg (pivots F m n k) ((n-k+1)*m)) := by
  obtain ⟨a,b,c,d,f⟩ := order F m n k
  have h := r.high
  have z := r.top
  have q : F ≤ source F m k := Nat.le_add_right ..
  have e := suffix_end F m hk
  have p := pivot_end F m n k
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, r.top,
    Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_⟩, Finset.disjoint_left.mpr ?_⟩
  all_goals
    intro i hi hj
    rw [mem_rg] at hi hj
    omega

theorem cache_frame {i : ℕ}
    (hi : i ∈ CacheRAM.fullWrites (pivots F m n k) (cacheBase F m n k) m (n-k)) :
    (20 ≤ i ∧ i ≤ 40) ∨ (210 ≤ i ∧ i ≤ 228) ∨ i = 256 ∨
    pivots F m n k ≤ i ∧ i < next F m n k := by
  simp only [CacheRAM.fullWrites, CacheRAM.prepareWrites, CacheRAM.writes, CacheRAM.savedRegs,
    CacheRAM.restoredRegs, GramRAM.fullWrites, GramRAM.stageWrites, GramRAM.mem_stageLocal,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, CacheRAM.mem_bank, mem_rg,
    pivot_end] at hi
  have := (order F m n k).2.2.2.1
  unfold next
  omega

theorem sub_full (F m n k : ℕ) :
    prepareWrites F m n k ⊆ writes F m n k ∧
    CacheRAM.fullWrites (pivots F m n k) (cacheBase F m n k) m (n-k) ⊆ writes F m n k := by
  obtain ⟨a,b,c,d,h⟩ := order F m n k
  constructor
  · intro i hi
    rw [prepareWrites, mem_region] at hi
    rw [writes, mem_region]
    omega
  · intro i hi
    have := cache_frame hi
    rw [writes, mem_region]
    omega

/-- No primitivity or reduced-denominator assumption is needed. -/
theorem suffix (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col) (hk : k ≤ n) :
    Represents (columns X y k) (rhs X y k) (scale X y D k)
      (Projector.image A k) (projectOff A k t) ∧
    LinearIndependent ℚ (Projector.image A k).col :=
  CacheLeaf.suffix rep full hk rfl

theorem sizes (ind : LinearIndependent ℚ (GramCore.basis X).col)
    (small : GramRAM.Small w X y) (hd : bits D ≤ e) (k : ℕ) :
    GramRAM.Small (GramActual.field m n w) (columns X y k) (rhs X y k) ∧
      bits (scale X y D k) ≤ GramActual.field m n w + e := by
  have fit := GramActual.fits ind small k
  exact ⟨⟨fun j => fit.2.1 (Pick.offset k j), fit.2.2⟩,
    (LinftySVP.Algorithm.bits_mul_bound ..).trans (Nat.add_le_add fit.1 hd)⟩

/-- The two data views contain identical signed words. -/
structure Views (F : ℕ) (X : Data m n) (y : Column m) (k : ℕ) (v : Memory) : Prop where
  packed : GramRAM.Packed v (source F m k) (columns X y k) (rhs X y k)
  mat : Edge.TableAt v (matrix F m n) (projected X y k)
  vec : Edge.RowAt v (target F m n k) (rhs X y k)

theorem Views.keep (h : Views F X y k v) (hk : k ≤ n)
    (fr : ∀ i, F ≤ i → i < pivots F m n k → u i = v i) : Views F X y k u := by
  obtain ⟨a,b,c,_,_⟩ := order F m n k
  refine ⟨?_,?_,?_⟩
  · intro j hj i
    have off := Nat.mul_le_mul_right m hj
    have lim := suffix_end F m hk
    rw [Nat.succ_mul] at lim
    have q : F ≤ source F m k := Nat.le_add_right ..
    exact (fr _ (by omega) (by omega)).trans (h.packed j hj i)
  · intro i j
    have := Edge.flat_bound i j
    exact (fr _ (by omega) (by unfold pivots target WeightJoin.targetBase; omega)).trans (h.mat i j)
  · intro i
    exact (fr _ (by omega) (by unfold pivots; omega)).trans (h.vec i)

#print axioms affine
#print axioms Room.cache
#print axioms suffix
#print axioms sizes
#print axioms Views.keep

end CVPRelease.LayerCache
