import ExactCVP.ReleaseLayerCachePrepare

/-! # Construction of exactly one cache, with preservation at every prefix -/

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

/-- The cache specification refers to the current integer input, including
its actual common denominator. -/
def Complete (F : ℕ) (X : Data m n) (y : Column m) (D : ℤ) (k : ℕ) :=
  CacheRAM.Complete (pivots F m n k) (source F m k) (cacheBase F m n k)
    (scale X y D k) (columns X y k) (rhs X y k)

structure Result (F : ℕ) (X : Data m n) (y : Column m) (D : ℤ) (k : ℕ)
    (u : Memory) : Prop where
  views : Views F X y k u
  ports : Ports F m n k (scale X y D k) u
  built : Complete F X y D k u

theorem Result.materialized (out : Result F X y D k u) :
    CacheRAM.Materialized (cacheBase F m n k) (current X y D k) u := out.built.cache

theorem Ready.during (h : Ready F X y D k v) (hf : 265 ≤ F) (hk : k ≤ n)
    (fr : SameOutside (CacheRAM.fullWrites (pivots F m n k) (cacheBase F m n k) m (n-k)) v u) :
    Views F X y k u ∧ Ports F m n k (scale X y D k) u := by
  obtain ⟨a,b,c,_,_⟩ := order F m n k
  have keep (i : ℕ) (lo : 180 ≤ i) (hi : i ≤ 186) : u i = v i := by
    apply fr
    intro bad
    have := cache_frame bad
    omega
  have p := h.ports
  refine ⟨h.views.keep hk ?_, (keep 180 (by decide) (by decide)).trans p.cols,
    (keep 181 (by decide) (by decide)).trans p.den, (keep 182 (by decide) (by decide)).trans p.mat,
    (keep 183 (by decide) (by decide)).trans p.vec, (keep 184 (by decide) (by decide)).trans p.dest,
    (keep 185 (by decide) (by decide)).trans p.cursor, (keep 186 (by decide) (by decide)).trans p.rank⟩
  intro i lo hi
  apply fr
  intro bad
  have := cache_frame bad
  omega

/-- Every prefix protects the caller's bank, earlier allocations and the
entire tail. The zero-tail implication is the only use of cleanliness. -/
structure Preserved (g F stop : ℕ) (X : Data m n) (y : Column m) (D : ℤ)
    (k : ℕ) (v u : Memory) : Prop where
  low : ∀ i, 140 ≤ i → i < 180 → u i = v i
  prior : ∀ i, 257 ≤ i → i < F → u i = v i
  tail : ∀ i, stop ≤ i → u i = v i
  input : Input g F X y D k u
  clean : Guest.Clean F v → Guest.Clean stop u

theorem preserved {stop : ℕ} (l : Layout g F m n) (h : Input g F X y D k v)
    (hs : F ≤ stop) (fr : SameOutside (region F stop) v u) :
    Preserved g F stop X y D k v u := by
  have hf := l.front
  have low (i : ℕ) (lo : 140 ≤ i) (hi : i < 180) : u i = v i :=
    fr i (by rw [mem_region]; omega)
  have prior (i : ℕ) (lo : 257 ≤ i) (hi : i < F) : u i = v i :=
    fr i (by rw [mem_region]; omega)
  have tail (i : ℕ) (hi : stop ≤ i) : u i = v i := fr i (by rw [mem_region]; omega)
  refine ⟨low, prior, tail, ⟨(low 160 (by decide) (by decide)).trans h.dim,
    (low 161 (by decide) (by decide)).trans h.rank, (low 162 (by decide) (by decide)).trans h.base,
    (low 163 (by decide) (by decide)).trans h.den, (low 164 (by decide) (by decide)).trans h.cursor,
    (low 170 (by decide) (by decide)).trans h.offset, ?_⟩,
    fun clean i hi => (tail i hi).trans (clean i (hs.trans hi))⟩
  intro j hj i
  have a := l.high
  have b := l.stop
  rw [Nat.succ_mul] at b
  have := Nat.mul_le_mul_right m hj
  exact (prior _ (by omega) (by omega)).trans (h.original j hj i)

theorem exact_run (l : Layout g F m n) (r : Room W F m n k) (h : Input g F X y D k v)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col) (hk : k ≤ n)
    (small : GramRAM.Small w X y) (den : bits D ≤ e) (wide : width m n w e ≤ W.width) :
    ∃ b u, ExactRun W prepareText v b (prepareTicks m n k) (prepareWrites F m n k) ∧
      Ready F X y D k b ∧
      ExactRun W CacheRAM.fullText b u (CacheRAM.fullTicks m (n-k))
        (CacheRAM.fullWrites (pivots F m n k) (cacheBase F m n k) m (n-k)) ∧
      ExactRun W text v u (ticks m n k) (writes F m n k) ∧ Result F X y D k u := by
  have ind := rep.independent full
  obtain ⟨b,path,ready⟩ := prepare_exact l r h hk ind small den wide
  obtain ⟨p,li⟩ := suffix rep full hk
  obtain ⟨lay,sep⟩ := r.cache hk
  obtain ⟨sm,hd⟩ := sizes ind small den k
  have fits : bits (scale X y D k) ≤ W.width := hd.trans (by unfold width at wide; omega)
  obtain ⟨u,last,done⟩ := CacheRAM.full_exact lay sep ready.initial (p.independent li)
    sm p.pos (fits.trans (ColumnRAM.env_width _)) (cache_wide k wide)
  obtain ⟨views,ports⟩ := ready.during l.front hk last.frame
  obtain ⟨sub,sub'⟩ := sub_full F m n k
  exact ⟨b,u,path,ready,last,(path.enlarge sub).seq (last.enlarge sub'),views,ports,done⟩

/-- A composable call, valid even for arbitrary contents at and beyond F. -/
theorem runs (l : Layout g F m n) (h : Input g F X y D k v)
    (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col) (hk : k ≤ n) :
    Runs (inputWindow F X y D k) text v (ticks m n k) (writes F m n k)
      (Result F X y D k) := by
  obtain ⟨_,_,_,_,_,path,res⟩ := exact_run l (l.room k (ScaledWeights.basisBits X y) (bits D))
    h rep full hk (ScaledWeights.basis_small X y) le_rfl le_rfl
  exact path.runs res

#print axioms Result.materialized
#print axioms Ready.during
#print axioms preserved
#print axioms exact_run
#print axioms runs

end CVPRelease.LayerCache
