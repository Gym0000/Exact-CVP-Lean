import ExactCVP.ReleaseWindowStepPlaced

/-! # Arbitrary dirty scratch and a scaled two-column fixture -/

namespace CVPRelease.WindowStep

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Random (bits_mul_le)
open CVPBase
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized diagonals predecessors denominator)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction Represents Arrays pivots power fourth scaled)
open ExpLoop (Exact)

variable {m n h a i H : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window}

/-- Install only the arguments and cache. Every possible old value of
every writable word, including the transfer register, is allowed. -/
theorem dirty_input (dirty : Memory) (high : 257 ≤ a) (pos : 0 < C.denominator)
    (h : ℕ) (p : Fraction) :
    ∃ u, Input a h C p u ∧ ∀ r ∈ writes, u r = dirty r := by
  obtain ⟨v, init, keep⟩ := AdjCheck.dirty_input dirty high pos
  let u := ((((v.update 205 n).update 210 a).update 211 h).update 212 p.num).update 213 p.den
  have upper (r : ℕ) (hr : a ≤ r) : u r = v r := by
    simp [u, Finsupp.update_apply, show r ≠ 205 by omega, show r ≠ 210 by omega,
      show r ≠ 211 by omega, show r ≠ 212 by omega, show r ≠ 213 by omega]
  have mat : Materialized a C u := by
    refine ⟨fun i j => (upper _ ?_).trans (init.cache.entries i j),
      fun i => (upper _ ?_).trans (init.cache.target i),
      fun i => (upper _ ?_).trans (init.cache.diag i),
      fun i => (upper _ ?_).trans (init.cache.prev i),
      (upper _ ?_).trans init.cache.den, pos⟩
    all_goals try simp only [denominator, predecessors, diagonals, CacheRAM.targets]
    all_goals omega
  refine ⟨u, ⟨?_, ?_, ?_, ?_, ?_, mat⟩, ?_⟩
  · simp [u, Finsupp.update_apply]
  · simp [u, Finsupp.update_apply]
  · simp [u, Finsupp.update_apply]
  · simp [u, Finsupp.update_apply]
  · simp [u, Finsupp.update_apply]
  · intro r hr
    rw [mem_writes] at hr
    rw [← keep r (by omega) (by omega) (by omega)]
    simp [u, Finsupp.update_apply, show r ≠ 205 by omega, show r ≠ 210 by omega,
      show r ≠ 211 by omega, show r ≠ 212 by omega, show r ≠ 213 by omega]

/-- A nonminimal scale of three on an integral basis. The second
column has an extra component along the first. -/
def testX : Data 2 2 := fun j i =>
  if i.val = 0 then (if j.val = 0 then 3 else -21)
  else if j.val = 0 then 0 else 103079215104

def testY : Column 2 := fun _ => -6
def testA : Basis 2 2 := fun i j => (3 : ℚ)⁻¹ * testX j i
def testC := cache 3 testX testY

theorem test_rep : GramRebase.Represents testX testY 3 testA (fun _ => -2) := by
  refine ⟨by decide,fun j => ?_,?_⟩
  · rw [GramCore.basis_col, GramCore.cast_eq]
    funext i
    simp [Matrix.col_apply, testA]
  · rw [GramCore.cast_eq]
    funext i
    norm_num [testY]

theorem test_full : LinearIndependent ℚ testA.col := by
  rw [Fintype.linearIndependent_iff]
  intro g eq j
  have x := congrFun eq 0
  have y := congrFun eq 1
  norm_num [Fin.sum_univ_succ, Matrix.col_apply, testA, testX] at x y
  fin_cases j <;> simp <;> linarith

def testData (j : Fin 2) : ℚ := if j.val = 0 then 1 else 1180591620717411303424

theorem test_pivots :
    testC.entries 0 0 = 9 ∧ testC.before 0 = 1 ∧
    testC.entries 1 1 = 95627921278110315577344 ∧ testC.before 1 = 9 := by decide

theorem test_lengths : gsLengthSq testA = testData := by
  funext j
  have eq := (AdjCheck.ratio test_rep test_full j).2.2
  change gsLengthSq testA j = (testC.entries j j : ℚ) / ((testC.before j : ℚ) * (3 : ℤ)^2) at eq
  rw [eq]
  obtain ⟨p, b, q, c⟩ := test_pivots
  fin_cases j <;> norm_num [testData, p, b, q, c]

/-- Nonzero placement with arbitrary initial scratch, prefix and continuation. -/
theorem test_run (dirty : Memory) (before after : Program) (hh : h ≤ 2) (hs : 0 < s)
    (val : (p.num : ℚ) / p.den = s) :
    let P := host before after
    let xs := Pick.suffixData testData h
    ∃ entry z : State, entry.pc = before.length ∧ entry.halted = false ∧
      Input 257 h testC p entry.mem ∧ (∀ r ∈ writes, entry.mem r = dirty r) ∧
      Placed 257 h testC p xs s P entry z (before.length+154) := by
  intro P xs
  obtain ⟨u, input, keep⟩ := dirty_input (C := testC) dirty (by decide : 257 ≤ 257)
    (by decide) h p
  let entry : State := { LinftySVP.Algorithm.init u with pc := before.length }
  obtain ⟨z, _, go⟩ := placed (entry := entry) test_rep test_full (by decide)
    (by decide) hh hs val input rfl
  refine ⟨entry, z, rfl, rfl, input, keep, ?_⟩
  unfold xs
  rw [← test_lengths]
  exact go P (host_at before after) _ le_rfl

#print axioms dirty_input
#print axioms test_rep
#print axioms test_lengths
#print axioms test_run

end CVPRelease.WindowStep
