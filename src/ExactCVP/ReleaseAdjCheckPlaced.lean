import ExactCVP.ReleaseAdjCheckCost

/-! # Correctness at return and throughout a placed invocation -/

namespace CVPRelease.AdjCheck

open CVPBase (gsLengthSq)
open Spec (Basis)
open GramCore (Data Column)
open GramRebase (Represents cache)
open LevelReuse (Cache)
open CacheRAM (cells)
open LinftySVP.Algorithm (Memory State Program run WellFormed)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {m n a w : ℕ} {X : Data m n} {y : Column m} {D : ℤ}
  {A : Basis m n} {t : Fin m → ℚ} {C : Cache n} {s u : Memory}
  {P : Program} {z : State}

/-- A rejecting run identifies the last pair that violated the test in
the current rational basis. The right index is zero-based. -/
def LastFailure (A : Basis m n) (u : Memory) : Prop :=
  ∃ i j : Fin n, j.val = i.val+1 ∧ u 30 = (j.val : ℤ) ∧
    2 * gsLengthSq A j < gsLengthSq A i ∧
    ∀ p q : Fin n, q.val = p.val+1 → j.val < q.val →
      gsLengthSq A p ≤ 2 * gsLengthSq A q

theorem last_failure (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (h : Verdict (cache D X y) n u) (zero : u 220 = 0) : LastFailure A u := by
  have bad : scan (cache D X y) n = false := by
    rw [h.flag] at zero
    cases eq : scan (cache D X y) n <;> simp_all only [Bool.toNat_true, Nat.cast_one,
      one_ne_zero]
  obtain ⟨j,hj,idx,fail,later⟩ := h.witness bad
  have nz : j.val ≠ 0 := by
    intro eq
    simp [gap,eq,previous] at fail
  let i : Fin n := ⟨j.val-1,by omega⟩
  have eq : j.val = i.val+1 := by dsimp [i]; omega
  refine ⟨i,j,eq,idx,lt_of_not_ge ?_,fun p q e lt => ?_⟩
  · exact fun le => (not_le.mpr fail)
      ((gap_iff _ i j eq).mpr ((compare_iff rep full i j).mpr le))
  · exact (compare_iff rep full p q).mp ((gap_iff _ p q e).mp (later q lt q.isLt))

structure Output (a : ℕ) (C : Cache n) (A : Basis m n) (u : Memory) : Prop where
  input : Input a C u
  flag : u 220 = ((Tiny.checked (Tiny.table A)).toNat : ℤ)
  accept : u 220 = 1 ↔ CVP.SmallRank.Adjacent A
  reject : u 220 = 0 ↔ ¬ CVP.SmallRank.Adjacent A
  failure : u 220 = 0 → LastFailure A u
  control : u ctl = 1

theorem checked_exact {W : Window} (rep : Represents X y D A t)
    (full : LinearIndependent ℚ A.col) (lay : Layout W a n w)
    (fit : Fits w (cache D X y)) (h : Input a (cache D X y) s) :
    ∃ u, Edge.ExactRun W text s u (ticks n) writes ∧ Output a (cache D X y) A u := by
  obtain ⟨u, path, keep, result, ctrl⟩ := scan_exact lay fit h
  have flag := result.flag
  rw [scan_checked rep full] at flag
  have yes : u 220 = 1 ↔ CVP.SmallRank.Adjacent A := by
    rw [flag]
    refine Iff.trans ?_ ((Tiny.checked_iff A).trans (and_iff_right full))
    cases Tiny.checked (Tiny.table A) <;> decide
  refine ⟨u,path,keep,flag,yes,?_,last_failure rep full result,ctrl⟩
  rw [← yes,flag]
  cases Tiny.checked (Tiny.table A) <;> decide

/-- The compositional library judgment, with no external width hypothesis. -/
theorem runs (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (high : 257 ≤ a) (h : Input a (cache D X y) s) :
    let C := cache D X y
    Runs (window a n (cacheBits C)) text s (ticks n) writes (Output a C A) ∧
      PrefixIn text s (ticks n) writes := by
  obtain ⟨_,path,out⟩ := checked_exact rep full (layout high n _) (cache_fits _) h
  exact ⟨path.runs out,path.writes⟩

/-- Alongside the live deterministic return, keep the library judgment,
the polynomial estimates and the protected memory at every prefix. -/
structure Execution (a : ℕ) (C : Cache n) (A : Basis m n) (P : Program) (z v : State) : Prop
    extends CacheRAM.Charged (window a n (cacheBits C)) P z v text 30 (ticks n) writes
      (Output a C A) where
  runs : Runs (window a n (cacheBits C)) text z.mem (ticks n) writes (Output a C A)
  prefixIn : PrefixIn text z.mem (ticks n) writes
  operands : PrefixBounds P z (ticks n) (a+cells n) (operandBudget a n (cacheBits C) z.pc)
  time : v.time ≤ z.time + fee a n (cacheBits C) z.pc
  space : WellFormed z → v.peak ≤ z.peak + 2 * fee a n (cacheBits C) z.pc
  preserved : ∀ j ≤ ticks n, ∀ r ∈ (run P j z).support, Input a C r.mem ∧
    (∀ x, 240 ≤ x → x ≤ 255 → r.mem x = z.mem x) ∧ ∀ x, 257 ≤ x → r.mem x = z.mem x

theorem placed (rep : Represents X y D A t) (full : LinearIndependent ℚ A.col)
    (high : 257 ≤ a) (h : Input a (cache D X y) z.mem)
    (live : z.halted = false) (here : At P z.pc (program z.pc)) :
    ∃ v, Execution a (cache D X y) A P z v := by
  obtain ⟨_,path,out⟩ := checked_exact rep full (layout high n _) (cache_fits _) h
  obtain ⟨v,done⟩ := CacheRAM.charge path out text_size live here
  obtain ⟨bounds,cost,peak⟩ := polynomial done
  refine ⟨v,done,done.runs,done.prefixIn,bounds,cost,peak,fun j hj r hr => ?_⟩
  have fr := (done.caller j hj r hr).2
  exact ⟨h.keep high fr,(protected_words fr).2.2⟩

#print axioms last_failure
#print axioms checked_exact
#print axioms runs
#print axioms placed
end CVPRelease.AdjCheck
