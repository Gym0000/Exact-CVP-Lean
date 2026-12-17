import ExactCVP.ReleaseLayerPriceProjection

/-! # Rank-one fixture with a dirty arithmetic bank and a negative seed -/

namespace CVPRelease.LayerPrice.Tests

open LinftySVP.Algorithm (Memory State Program init bits)
open LinftySVP.Algorithm.Structured (At)
open GramCore (Data Column)
open GramRebase (Represents cache)
open Spec (Basis Coeff)

def X : Data 1 1 := fun _ _ => 2
def y : Column 1 := fun _ => -3
def A : Basis 1 1 := 1
def target : Fin 1 → ℚ := fun _ => -3/2
def seed : PickScan.Fraction := ⟨-6,-4⟩
def args : ForestArgs.Args := ⟨1,1,0,1,0,1,270,false⟩
def rows (k N : ℕ) : List (Coeff (1-k)) := List.replicate N (fun _ => -1)

theorem count (k N : ℕ) : (rows k N).length = N := List.length_replicate

theorem layer : Layer A target X y 2 10 := by
  have full : LinearIndependent ℚ A.col := by
    have eq : A.col = fun i => Pi.single i (1:ℚ) := by
      funext i r
      simp only [A, Matrix.col_apply, Matrix.one_apply, Pi.single_apply]
    rw [eq]
    exact Pi.linearIndependent_single_one _ _
  have rep : Represents X y 2 A target := by
    refine ⟨by decide,?_,?_⟩
    · intro i
      funext r
      rw [GramCore.basis_col,GramCore.cast_eq]
      simp [X, A, Subsingleton.elim r i]
    · rw [GramCore.cast_eq]
      funext i
      norm_num [target,y]
  exact ⟨rep,full,by decide,by decide,
    ⟨fun _ _ => (by decide : bits 2 ≤ 10),fun _ => (by decide : bits (-3) ≤ 10)⟩,by decide⟩

def word (old : Memory) (k N i : ℕ) : ℤ :=
  if i = 140 ∨ i = 141 ∨ i = 143 ∨ i = 145 ∨ i = 160 ∨ i = 261 then 1 else
  if i = 142 ∨ i = 144 ∨ i = 147 then 0 else
  if i = 146 then 270 else if i = 167 then 265 else if i = 168 then N else
  if i = 171 ∨ i = 259 then -6 else if i = 172 then -4 else if i = 174 then k else
  if i = 180 then 263 else if i = 181 ∨ i = 262 ∨ i = 263 then 2 else
  if i = 184 then 258 else if i = 258 ∨ i = 260 then 4 else if i = 264 then -3 else
  if i = 265 ∨ i = 266 then -1 else old i

noncomputable def memory (old : Memory) (k N : ℕ) : Memory :=
  Finsupp.onFinset (Finset.range 270) (fun i => if i < 270 then word old k N i else 0)
    (by intro i hi; simp only [Finset.mem_range]; by_contra bad; simp [bad] at hi)

noncomputable def start (old : Memory) (k N : ℕ) : State :=
  {init (memory old k N) with pc := 3, time := 73, peak := 0}

def host : Program := [.halt, .halt, .halt] ++ (LayerTables.prefixCode 3 ++ [.randBit 139,.halt])

theorem site : Guest.Placed host 3 (LayerTables.prefixCode 3) := (At.self host).right.left

theorem ctx {k : ℕ} (hk : k ≤ 1) (N : ℕ) :
    LayerTables.Context args seed 258 (rows k N).length 1 k :=
  ⟨hk,by decide,by decide,by decide⟩

theorem cache_at (old : Memory) (k N : ℕ) :
    CacheRAM.Materialized 258 (cache 2 X y) (start old k N).mem := by
  refine ⟨?_,?_,?_,?_,rfl,by decide⟩
  · intro i j
    fin_cases i
    fin_cases j
    rfl
  all_goals intro i; fin_cases i; rfl

theorem row_eq {k N : ℕ} (i : Fin (rows k N).length) (j : Fin (1-k)) :
    (rows k N).get i j = -1 := by
  exact congrFun (List.mem_replicate.mp (List.get_mem (rows k N) i)).2 j

theorem controls {k N : ℕ} (hn : N ≤ 2) : Controls args seed (rows k N) 3 10 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_,?_,by decide⟩
  · intro i j
    rw [row_eq]
    decide
  · rw [count]
    exact (Setup.size_self N).trans (by omega)

theorem feed (old : Memory) {k N : ℕ} (hk : k ≤ 1) (hn : N ≤ 2) :
    LayerScale.Feed args X y 2 263 265 k (rows k N) seed (start old k N) := by
  have len := count k N
  refine ⟨⟨by decide,by decide⟩,rfl,hk,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,⟨by decide,by decide,by decide,?_⟩,?_,?_,?_,rfl⟩
  · rw [len]; rfl
  · have bound := Nat.mul_le_mul hn (Nat.sub_le 1 k)
    change 265 + (rows k N).length * (1-k) ≤ 270
    rw [len]
    omega
  · intro c hc i
    fin_cases i
    interval_cases c <;> rfl
  · intro i j
    rw [row_eq]
    have ix : i.val ≤ 1 := by omega
    have jx : j.val = 0 := by omega
    have step (q : ℕ) : q * (1-k) = q := by rw [show 1-k = 1 by omega, Nat.mul_one]
    rw [jx, step]
    rcases show i.val = 0 ∨ i.val = 1 by omega with e | e <;> rw [e] <;> rfl
  · intro i hi
    change (if i < 270 then word old k N i else 0) = 0
    exact ite_eq_right (not_lt.mpr hi)

#print axioms host
#print axioms layer
#print axioms cache_at
#print axioms feed
end CVPRelease.LayerPrice.Tests
