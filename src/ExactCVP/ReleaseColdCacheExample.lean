import ExactCVP.ReleaseColdCacheBoundary

/-! # A relocated signed rectangle with an incompatible old cache -/
namespace CVPRelease.ColdCache

open LinftySVP.Algorithm (bits addressBits Memory State Program run WellFormed)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Spec (Basis cvpBits)
open GramScale (columns rhs)
open Edge (ExactRun RowAt TableAt)

namespace Boundary

open LinftySVP.Algorithm (Instr)

/-- The one-word gap at 286 is intentional. The target ends at 290,
and both saved words may have any sign and any magnitude. -/
theorem fixture (s : Memory) (clean : Guest.Clean 290 s) :
    ∃ u, Input 280 287 290 current target u ∧ CacheRAM.Materialized 265 oldCache u ∧
      u 243 = 12 ∧ u 224 = s 224 ∧ u 231 = s 231 ∧ u 257 = s 257 ∧ u 286 = s 286 ∧
      u 256 = s 256 ∧ u 20 = s 20 ∧ u 202 = s 202 ∧ u 203 = s 203 := by
  let a := (((s.update 212 290).update 220 6).update 221 280).update 222 287
  let b := ((a.update 240 2).update 241 3).update 243 12
  obtain ⟨r, raw, first⟩ := GridFilter.install b 265 (CacheRAM.words oldCache)
  obtain ⟨v, rows, second⟩ := GridFilter.install r 280 [3,-6,6,6,0,6]
  obtain ⟨u, vec, third⟩ := GridFilter.install v 287 [-2,12,-6]
  rw [CacheRAM.words_length, CacheRAM.cells] at first
  have same (i : ℕ) (h : i < 265 ∨ i = 286 ∨ 290 ≤ i) : u i = b i := by
    rw [third i (by simp only [List.length_cons, List.length_nil]; omega),
      second i (by simp only [List.length_cons, List.length_nil]; omega), first i (by omega)]
  have old : CacheRAM.Materialized 265 oldCache u := by
    apply AdjCheck.of_words (by decide +kernel)
    intro i
    have idx := i.isLt.trans_eq (CacheRAM.words_length _)
    rw [CacheRAM.cells] at idx
    exact (third _ (by left; omega)).trans ((second _ (by left; omega)).trans (raw i))
  have matrix : TableAt u 280 (ScoreRAM.clearedX current target) := by
    rw [Edge.tableAt_iff_words, show zm (Matrix.of (ScoreRAM.clearedX current target)) =
      [3,-6,6,6,0,6] by decide +kernel]
    intro i
    have idx : i.val < 6 := i.isLt
    exact (third _ (by left; omega)).trans (rows i)
  have tgt : RowAt u 287 (ScoreRAM.clearedV current target) := by
    rw [Edge.rowAt_iff_words, show List.ofFn (ScoreRAM.clearedV current target) =
      [-2,12,-6] by decide +kernel]
    exact vec
  have tail : Guest.Clean 290 u := by
    intro i hi
    have ne (j : ℕ) (hj : j < 290) : i ≠ j := by omega
    rw [same i (by omega)]
    simp (disch := decide) [a, b, Finsupp.update_apply, ne, clean i hi]
  refine ⟨u, ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide,
    matrix, tgt, tail⟩, old, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [same _ (by decide)] <;> simp [a, b, Finsupp.update_apply, changed.2.2.1]

/-- The old denominator is 12 and the new one is 6. The full 11-word
chart and all 9 column words are checked, including the original target
products and an off-diagonal zero. The host continues at PC 751. -/
theorem relocated (s : Memory) (clean : Guest.Clean 290 s) (time peak : ℕ) (rest : Program) :
    let P := List.replicate 512 (.halt : Instr) ++ (program 512 ++ rest)
    ∃ u y, let z : State := ⟨512, u, false, time, peak⟩
      Input 280 287 290 current target u ∧
      run P 922 z = PMF.pure y ∧ y.pc = 751 ∧ y.halted = false ∧
      CacheRAM.Materialized 265 oldCache y.mem ∧
      ¬ CacheRAM.Materialized 265 (LevelReuse.prepare current target) y.mem ∧
      y.mem 243 = 12 ∧ y.mem 220 = 6 ∧ y.mem 226 = 290 ∧ y.mem 227 = 308 ∧ y.mem 212 = 319 ∧
      y.mem 224 = s 224 ∧ y.mem 231 = s 231 ∧ y.mem 257 = s 257 ∧ y.mem 286 = s 286 ∧
      WordsAt y.mem 290 [3,6,0,-6,6,6,-2,12,-6] ∧
      WordsAt y.mem 308 [45,18,0,4536,66,972,45,4536,1,45,6] ∧
      CacheRAM.Stores P z 922 308 2 y.mem ∧ Guest.Clean 319 y.mem ∧
      DenomRAM.Billed P z y 922 ∧ ∀ k, run P (922+k) z = run P k y := by
  intro P
  obtain ⟨u, input, old, den, moves, height, low, gap, _⟩ := fixture s clean
  let z : State := ⟨512, u, false, time, peak⟩
  have here : At P 512 (program 512) := by
    simpa only [List.length_replicate, Nat.zero_add] using (At.self P).right.left
  obtain ⟨y, path⟩ := placed (x := z) input independent rfl here
  have out := path.result
  have kept : CacheRAM.Materialized 265 oldCache y.mem := by
    apply WarmClear.Caches.keep_cache old
    intro i hi lt
    rw [CacheRAM.cells] at lt
    exact out.high _ (by omega) (by omega)
  have cols := WarmClear.Boundary.gram_words out.packed
  have cache := out.cache.flat
  rw [expected_columns] at cols
  rw [expected_chart] at cache
  exact ⟨u, y, input, path.deterministic, path.next, path.live, kept, old_incompatible kept,
    (out.low 243 (by unfold held; decide)).trans den, out.scale.trans (input.scale.trans
      (by rw [changed.2.2.1]; rfl)), out.cols, out.cachePtr, out.cursor,
    out.moves.trans moves, out.height.trans height,
    (out.high 257 le_rfl (by decide)).trans low, (out.high 286 (by decide) (by decide)).trans gap,
    cols, cache, path.stores, out.clean, path.bill, path.continue⟩

theorem empty_fixture (f : ℕ) (hf : 265 ≤ f) (left right : ℤ) :
    ∃ s, Input f f f (0 : Basis 0 0) 0 s ∧ s 224 = left ∧ s 231 = right := by
  let a := (((0 : Memory).update 212 f).update 220 1).update 221 f
  let b := (a.update 222 f).update 224 left
  let s := b.update 231 right
  have tail : Guest.Clean f s := by
    intro i hi
    have ne (j : ℕ) (hj : j < 265) : i ≠ j := by omega
    simp (disch := decide) only [s, b, a, Finsupp.update_apply, ne, ↓reduceIte, Finsupp.zero_apply]
  refine ⟨s, ⟨?_, ?_, ?_, ?_, ?_, ?_, hf, hf, le_rfl, le_rfl, fun i => Fin.elim0 i,
    fun i => Fin.elim0 i, tail⟩, ?_, ?_⟩ <;>
    simp [s, b, a, Finsupp.update_apply, Twice.inputDen]

/-- Exponentially distant code and data, with two large saved words
of opposite signs. Both addresses contribute only their binary sizes. -/
theorem large (k time peak : ℕ) (rest : Program) :
    let f : ℕ := 2^(k+9)
    let pc : ℕ := 2^(k+13)
    let P := List.replicate pc (.halt : Instr) ++ (program pc ++ rest)
    ∃ s y, let z : State := ⟨pc, s, false, time, peak⟩
      run P 85 z = PMF.pure y ∧ y.pc = pc+239 ∧
      y.mem 224 = ((2^k : ℕ) : ℤ) ∧ y.mem 231 = -((2^(k+19) : ℕ) : ℤ) ∧
      y.mem 226 = (f : ℤ) ∧ y.mem 227 = (f : ℤ) ∧ y.mem f = 1 ∧
      y.mem 212 = ((f+1 : ℕ) : ℤ) ∧ Guest.Clean (f+1) y.mem ∧
      y.time ≤ time + cost 0 0 (2*k+25) (k+10) (k+14) := by
  intro f pc P
  have hf : 265 ≤ f := (by decide : 265 ≤ 2^9).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
  obtain ⟨s, input, pos, neg⟩ := empty_fixture f hf ((2^k : ℕ) : ℤ) (-((2^(k+19) : ℕ) : ℤ))
  let z : State := ⟨pc, s, false, time, peak⟩
  let B : Basis 0 0 := 0
  let t : Fin 0 → ℚ := 0
  have here : At P pc (program pc) := by
    simpa only [List.length_replicate, Nat.zero_add] using (At.self P).right.left
  obtain ⟨y, d⟩ := placed (x := z) input linearIndependent_empty_type rfl here
  have out := d.result
  have size : width B t s = 2*k+25 := by
    have len : (cvpBits B t).length = 4 := Wire.cvpBits_zero_rows_length B t
    rw [width, len, pos, neg, Setup.bits_nat, Nat.size_pow]
    change 4 + (k+1) + (-((2^(k+19) : ℕ) : ℤ)).natAbs.size = _
    rw [Int.natAbs_neg, Int.natAbs_natCast, Nat.size_pow]
    omega
  have clock : y.time ≤ time + cost 0 0 (width B t s) f.size pc.size := d.clock
  rw [size, show f.size = k+10 from Nat.size_pow, show pc.size = k+14 from Nat.size_pow] at clock
  exact ⟨s, y, d.deterministic, d.next, out.moves.trans pos, out.height.trans neg,
    out.cols, out.cachePtr, out.canonical.trans (by simp [Twice.inputDen]), out.cursor, out.clean, clock⟩

#print axioms fixture
#print axioms relocated
#print axioms large
end Boundary
end CVPRelease.ColdCache
