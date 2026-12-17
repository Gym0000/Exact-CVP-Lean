import ExactCVP.ReleaseVarianceRAMLayout

/-! # Realizability on arbitrary dirty memory -/

namespace CVPRelease.VarianceRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open ScalarBounds (ratBits tapeBound)
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)


def packed (base k : ℕ) : Bases := ⟨base, base+k, base+k+k, base+k+k+k⟩

variable {base k : ℕ}

theorem packed_separate (high : 256 < base) (k : ℕ) : Separate (packed base k) k := by
  constructor
  all_goals simp only [packed]
  all_goals first | omega | (apply apart_disjoint; unfold apart; omega)

private theorem placeWords (dirty : Memory) (base : ℕ) (xs : List ℤ) :
    ∃ m, WordsAt m base xs ∧ SameOutside (rg base xs.length) dirty m := by
  induction xs generalizing base with
  | nil => exact ⟨dirty, wordsAt_nil _ _, SameOutside.refl _ _⟩
  | cons z tail ih =>
    obtain ⟨u, words, f⟩ := ih (base+1)
    refine ⟨u.update base z, wordsAt_cons.mpr ⟨by simp, ?_⟩, ?_⟩
    · intro i
      rw [Finsupp.update_apply, ite_eq_right (show base+1+i.val ≠ base by omega)]
      exact words i
    · intro i hi
      simp only [mem_rg, List.length_cons] at hi
      rw [Finsupp.update_apply, ite_eq_right (show i ≠ base by omega)]
      exact f i (by rw [mem_rg]; omega)

/-- A logical input fixture. It changes only the six descriptor words, k,
qs, p and the three arrays. Even the output buffer and stride stay dirty. -/
theorem packed_input (high : 256 < base) (x : Data k) (p : ℕ) (dirty : Memory) :
    let a := packed base k
    ∃ m, Input x a p m ∧
      SameOutside (rg 200 6 ∪ {251, 252, 255} ∪ rg base (3*k)) dirty m ∧
      (∀ j, a.qs ≤ j → m j = dirty j) ∧
      (∀ j, 210 ≤ j → j ≤ 213 → m j = dirty j) ∧
      m 254 = dirty 254 ∧ m 256 = dirty 256 := by
  intro a
  let ctrl := ((dirty.update 251 (k : ℤ)).update 252 (a.qs : ℤ)).update 255 (p : ℤ)
  have c : SameOutside {251, 252, 255} dirty ctrl := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [ctrl, Finsupp.update_apply, hi.1, hi.2.1, hi.2.2]
  obtain ⟨v, regs, f⟩ := placeWords ctrl 200 (descriptor x a)
  have len : (descriptor x a).length = 6 := rfl
  rw [len] at f
  obtain ⟨m, arrays, g⟩ := placeWords v base (vw x.d ++ (vw x.e ++ vw x.delta))
  have count (z : Fin k → ℤ) : (vw z).length = k := List.length_ofFn
  rw [List.length_append, List.length_append, count, count, count, show k+(k+k) = 3*k by omega] at g
  rw [ReverseRAM.array_append, ReverseRAM.array_append, count, count] at arrays
  have keep (i : ℕ) (hi : i ≤ 256) := g i (by rw [mem_rg]; omega)
  have same : SameOutside (rg 200 6 ∪ {251, 252, 255} ∪ rg base (3*k)) dirty m := by
    have h := (c.union_trans f).union_trans g
    rwa [Finset.union_comm {251, 252, 255}] at h
  have start : Input x a p m := by
    apply input_iff.mpr
    refine ⟨?_, ?_, ?_, ?_, arrays⟩
    · intro i
      have := i.isLt.trans_eq len
      exact (keep _ (by omega)).trans (regs i)
    all_goals
      rw [keep _ (by decide), f _ (by rw [mem_rg]; omega)]
      simp [ctrl, Finsupp.update_apply]
  refine ⟨m, start, same, ?_, ?_, same 254 ?_, same 256 ?_⟩
  · intro j hj
    change base+k+k+k ≤ j at hj
    apply same
    simp only [Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]
    omega
  · intro j lo hi
    apply same
    simp only [Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]
    omega
  all_goals
    simp only [Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton]
    omega

#print axioms packed
#print axioms packed_separate
#print axioms packed_input

end CVPRelease.VarianceRAM
