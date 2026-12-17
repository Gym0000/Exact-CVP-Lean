import ExactCVP.ReleaseAuxRowsForest

/-! # Raw packed input and projected common scales -/

namespace CVPRelease.AuxRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber (Maps)
open EndLeaf (Request)
open GramRebase (Represents cache)
open ShearRAM (rowLen batchText batchTicks batchWrites)

variable {d r m c j src F : ℕ} {D : ℤ} {X : GramCore.Data m (15*d+r)}
  {y : GramCore.Column m} {q : Request d r m c} {C : LevelReuse.Cache (15*d+r)}
  {u v : Memory} {P : Program} {s z : State}
variable {n : ℕ}

theorem input_iff {A : LevelReuse.Cache n} {hk : c ≤ n} :
    Input A hk j src F u ↔
      257 < src ∧ src+c*n+c ≤ F ∧ WordsAt u src (integers A hk) ∧
      u 102 = j ∧ u 113 = F ∧ u 153 = n ∧ u 155 = src ∧ u 156 = c := by
  constructor
  · intro h
    exact ⟨h.high,h.room,(packed_iff.mp h.toPacked).2.2,
      h.level,h.free,h.rank,h.base,h.cut⟩
  · rintro ⟨high,room,data,level,free,rank,base,cut⟩
    exact ⟨packed_iff.mpr ⟨high,room,data⟩,level,free,rank,base,cut⟩

def registers : Finset ℕ := {102,113,153,155,156}

private theorem array (old : Memory) (p : ℕ) (xs : List ℤ) :
    ∃ u, WordsAt u p xs ∧ SameOutside (rg p xs.length) old u := by
  induction xs generalizing p with
  | nil => exact ⟨old,wordsAt_nil _ _,SameOutside.refl _ _⟩
  | cons x xs ih =>
    obtain ⟨v,tail,fr⟩ := ih (p+1)
    refine ⟨v.update p x, wordsAt_cons.mpr ⟨by simp,?_⟩,?_⟩
    · intro i
      rw [Finsupp.update_apply, ite_eq_right (show p+1+i.val ≠ p by omega)]
      exact tail i
    · intro i hi
      rw [mem_rg, List.length_cons] at hi
      rw [Finsupp.update_apply, ite_eq_right (show i ≠ p by omega)]
      exact fr i (by rw [mem_rg]; omega)

/-- Realizability over any memory. Only the five required registers
and the short packed interval are assigned, even for a zero cut. -/
theorem packed_input (A : LevelReuse.Cache n) (hk : c ≤ n) (j : ℕ)
    (high : 257 < src) (room : src+c*n+c ≤ F) (old : Memory) :
    ∃ u, Input A hk j src F u ∧ SameOutside (registers ∪ rg src (c*n+c)) old u ∧
      (∀ i, F ≤ i → u i = old i) ∧ (Guest.Clean F old → Guest.Clean F u) := by
  obtain ⟨v,words,fr⟩ := array old src (integers A hk)
  rw [integers_length] at fr
  let a := ((((v.update 102 j).update 113 F).update 153 n).update 155 src).update 156 c
  have keep : SameOutside registers v a := by
    intro i hi
    simp only [registers, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [a, Finsupp.update_apply, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2]
  have both : SameOutside (registers ∪ rg src (c*n+c)) old a := by
    rw [Finset.union_comm]
    exact fr.union_trans keep
  have endAt (i : ℕ) (hi : F ≤ i) : a i = old i := by
    apply both
    simp only [registers, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
    omega
  refine ⟨a,input_iff.mpr ⟨high,room,?_,?_,?_,?_,?_,?_⟩,both,endAt,
    fun clean i hi => (endAt i hi).trans (clean i hi)⟩
  · intro i
    exact (keep _ (by simp only [registers, Finset.mem_insert, Finset.mem_singleton]; omega)).trans
      (words i)
  all_goals simp [a, Finsupp.update_apply]

/-- Different valid scales can give different payloads and prices but
produce identical reduced rational words at the same relative offsets. -/
theorem scale_independent {D' : ℤ} {X' : GramCore.Data m (15*d+r)} {y' : GramCore.Column m}
    (rep : Represents X y D q.A q.t) (other : Represents X' y' D' q.A q.t)
    (full : LinearIndependent ℚ q.A.col) :
    ShearRAM.tableWords (cache D X y) (Shear.T q.M q.J) q.hk =
      ShearRAM.tableWords (cache D' X' y') (Shear.T q.M q.J) q.hk :=
  (CacheLeaf.arrays rep full).1.trans (CacheLeaf.arrays other full).1.symm

/-- Projecting a parent with independent columns supplies both mathematical
hypotheses of the writer. Neither endpoint of the projection is excluded. -/
theorem suffix_placed {l : ℕ} {A : Spec.Basis m n} {t : Fin m → ℚ}
    {U : GramCore.Data m n} {b : GramCore.Column m}
    (hd : d = 0) (level : q.J = j+1)
    (rep : Represents U b D A t) (full : LinearIndependent ℚ A.col)
    (cut : l ≤ n) (dim : n-l = 15*d+r)
    (basis : q.A = CacheLeaf.suffixBasis A dim)
    (target : q.t = RationalChart.projectOff A l t)
    (h : Input (CacheLeaf.suffixCache U b D dim) q.hk j src F s.mem)
    (live : s.halted = false) (site : At P s.pc (image s.pc)) :
    ∃ z k, Execution (CacheLeaf.suffixCache U b D dim) q src F P s z k ∧
      ForHeaders q F z.mem := by
  obtain ⟨scaled,ind⟩ := CacheLeaf.suffix rep full cut dim
  rw [← basis, ← target] at scaled
  rw [← basis] at ind
  obtain ⟨z,k,e⟩ := placed hd level scaled ind h live site
  exact ⟨z,k,e,e.result.headers hd⟩

#print axioms input_iff
#print axioms packed_input
#print axioms scale_independent
#print axioms suffix_placed

end CVPRelease.AuxRows
