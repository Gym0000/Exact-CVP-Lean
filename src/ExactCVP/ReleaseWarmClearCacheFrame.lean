import ExactCVP.ReleaseWarmClearCacheCall

/-! # Separating the two Gram calls and retaining the original allocation -/

namespace CVPRelease.WarmClear

open LinftySVP.Algorithm (Memory bits addressBits State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun RowAt TableAt)
open Spec (Basis fractions rows)
open ActualTags (queries bitLift)

namespace Caches
open GramScale (columns rhs)

variable {s u : Memory} {p q a m n b f : ℕ}
  {B : Basis m n} {t : Fin m → ℚ} {C : LevelReuse.Cache n}

theorem left_low (lo : 257 < f) (m n : ℕ) : 257 < gramBase (leftBase f n) m n :=
  by unfold gramBase scoreBase leftBase; omega

theorem right_low (lo : 257 < f) (m n : ℕ) : 257 < gramBase (rightBase f m n) m n := by
  rw [rightBase, after_eq]
  unfold gramBase scoreBase leftBase
  omega

theorem left_end (f m n : ℕ) :
    gramBase (leftBase f n) m n + (m*n+m) < limit f m n := by
  change scaleAt (leftBase f n) m n < scaleAt (rightBase f m n) m n + 1
  have := shape f m n
  omega

theorem right_end (f m n : ℕ) :
    gramBase (rightBase f m n) m n + (m*n+m) < limit f m n := Nat.lt_succ_self _

theorem high_limit (lo : 257 < f) (m n : ℕ) : 257 < limit f m n := by
  rw [limit_eq]; omega

theorem keep_old (fr : SameOutside (bothWrites f m n) s u)
    (i : ℕ) (lo : 257 < i) (lt : i < limit f m n) : u i = s i :=
  fr i (by rw [mem_both]; omega)

theorem keep_source (fr : SameOutside (bothWrites f m n) s u)
    (lo : 257 < gramBase q m n) (endp : gramBase q m n + (m*n+m) < limit f m n)
    (src : Cleared q B t s) :
    u (gramBase q m n+(m*n+m)) = (Twice.inputDen B t : ℤ) ∧
    GramRAM.Packed u (gramBase q m n) (columns B t) (rhs B t) := by
  refine ⟨(keep_old fr _ (by omega) endp).trans src.scale, fun j hj i => ?_⟩
  have lt := Edge.flat_bound (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (n+1)) i
  rw [count_eq] at lt
  change j*m + i.val < m*n+m at lt
  exact (keep_old fr _ (by omega) (by omega)).trans (src.packed j hj i)

theorem call_keep (fr : SameOutside (callWrites p a m n) s u) (lp : 257 < p) (la : 257 < a)
    (i : ℕ) (hi : i = 201 ∨ i = 209 ∨ (235 ≤ i ∧ i ≤ 241)) : u i = s i :=
  fr i (by rw [mem_call]; omega)

theorem Saved.keep (h : Saved f m n s)
    (same : ∀ i : ℕ, i = 201 ∨ i = 209 ∨ (235 ≤ i ∧ i ≤ 238) → u i = s i) :
    Saved f m n u :=
  ⟨(same 209 (by decide)).trans h.height, (same 201 (by decide)).trans h.cols,
    (same 235 (by decide)).trans h.one, (same 236 (by decide)).trans h.start,
    (same 237 (by decide)).trans h.length, (same 238 (by decide)).trans h.right⟩

theorem keep_cache (cache : CacheRAM.Materialized a C s)
    (eq : ∀ i, a ≤ i → i < a+CacheRAM.cells n → u i = s i) :
    CacheRAM.Materialized a C u := by
  have last := CacheRAM.end_eq a n
  unfold CacheRAM.denominator CacheRAM.predecessors CacheRAM.diagonals CacheRAM.targets at last
  refine ⟨fun i j => (eq _ ?_ ?_).trans (cache.entries i j),
    fun i => (eq _ ?_ ?_).trans (cache.target i),
    fun i => (eq _ ?_ ?_).trans (cache.diag i),
    fun i => (eq _ ?_ ?_).trans (cache.prev i),
    (eq _ ?_ ?_).trans cache.den, cache.positive⟩
  all_goals
    try simp only [CacheRAM.denominator, CacheRAM.predecessors, CacheRAM.diagonals, CacheRAM.targets]
    first | omega | (have := Edge.flat_bound i j; omega)

theorem keep_first (lo : 257 < f)
    (cache : CacheRAM.Materialized (leftCache f m n) C s)
    (fr : SameOutside ({240,241} ∪ (callWrites (limit f m n) (rightCache f m n) m n ∪ {213})) s u) :
    CacheRAM.Materialized (leftCache f m n) C u := by
  have high := high_limit lo m n
  apply keep_cache cache
  intro i hlo hhi
  apply fr
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_call,
    count_eq, rightCache, leftCache] at hlo hhi ⊢
  omega

theorem held_sub : held ⊆ bothWrites f m n := by
  intro i hi
  rw [held, mem_rg] at hi
  rw [mem_both]
  omega

theorem first_sub :
    callWrites (limit f m n) (leftCache f m n) m n ⊆ bothWrites f m n :=
  Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left

theorem second_sub :
    callWrites (limit f m n) (rightCache f m n) m n ⊆ bothWrites f m n :=
  Finset.subset_union_right

theorem next_sub : ({240,241} : Finset ℕ) ⊆ bothWrites f m n :=
  Finset.Subset.trans (show ({240,241} : Finset ℕ) ⊆ held by decide) held_sub

theorem exit_sub : ({213} : Finset ℕ) ⊆ bothWrites f m n := by
  rw [Finset.singleton_subset_iff, mem_both]
  omega

#print axioms keep_first
#print axioms keep_source

end Caches
end CVPRelease.WarmClear
