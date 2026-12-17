import ExactCVP.ReleaseColumnRAMLink

/-! # Boundary executions starting from the original raw input -/

namespace CVPRelease.ColumnRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)

open LinftySVP.Algorithm (WellFormed space)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm (execute loadBits init)
open SafeStart (free)

namespace Boundary

/-- Both arrays are empty and all four base pointers may coincide.
Neither schedule parameter needs a lower bound. -/
theorem empty (c : Schedule) (B : Basis 0 0) (t : Fin 0 → ℚ) (rest : Program) :
    let P := fixed c ++ rest
    ∃ x z, execute P (cvpBits B t) 136 = PMF.pure x ∧
      run P 31 x = PMF.pure z ∧ execute P (cvpBits B t) 167 = PMF.pure z ∧
      z.pc = 261 ∧ z.halted = false ∧ z.mem 220 = 1 ∧ z.mem 219 = 0 ∧
      z.mem 212 = 392 ∧ z.mem 214 = 392 ∧ z.mem 215 = 392 ∧ z.mem 216 = 392 ∧
      z.mem 217 = 392 ∧ Guest.Clean 392 z.mem ∧
      (∀ a ≥ 257, z.mem a = x.mem a) ∧ ∀ fuel, execute P (cvpBits B t) (167+fuel) = run P fuel z := by
  intro P
  obtain ⟨x, z, h, first, _, law, pc, live, _, _, _, _, _, resume⟩ :=
    fixed_run (c := c) rest B t (by omega)
  have len : (cvpBits B t).length = 4 := Wire.cvpBits_zero_rows_length B t
  have k : SafeStart.fixedTicks c 0 0 (cvpBits B t).length = 136 := by
    rw [len, SafeStart.fixedTicks, SafeStart.total, (Branch.test_zero c).2.2]
    rfl
  have d : totalTicks c 0 0 (cvpBits B t).length = 167 := by rw [totalTicks, k]; rfl
  rw [k] at first
  rw [d] at law resume
  have out := h.result
  dsimp only at out
  rw [len] at out
  have den := out.prepared.common
  rw [show Twice.inputDen B t = 1 by simp [Twice.inputDen]] at den
  have selected := out.selected
  rw [SafeStart.initialWidth, (Branch.test_zero c).2.2] at selected
  refine ⟨x, z, first, h.phase.law, law, pc, live, den, selected, out.descriptors.dest,
    out.pointers.rowTarget, out.pointers.columns, out.pointers.target, out.pointers.next,
    out.clean, ?_, resume⟩
  intro a ha
  exact h.phase.exec.frame a (by rw [mem_writes]; omega)

/-- The column count need not fit the data interval. In particular this
covers a header of rank 2^128, with no division and no cache iteration. -/
theorem no_rows (c : Schedule) {n : ℕ} (B : Basis 0 n) (t : Fin 0 → ℚ)
    (schedule : 0 < n → 100000 ≤ c.q) :
    let L := (cvpBits B t).length
    ∃ x z, Client c B t (fixed c) x z ∧ run (fixed c) 31 x = PMF.pure z ∧
      z.mem 200 = ↑n ∧ z.mem 220 = 1 ∧ z.mem 217 = x.mem 206 ∧
      z.time ≤ x.time + fee L ∧ Guest.Clean (x.mem 206).toNat z.mem := by
  obtain ⟨x, z, h⟩ := fixed_placed B t schedule (At.self (fixed c))
  have k : ticks 0 n = 31 := by simp [ticks_eq]
  have d : Twice.inputDen B t = 1 := by simp [Twice.inputDen]
  have out := h.phase.result
  dsimp only at out
  have endp := out.pointers.next
  have clean := out.clean
  simp only [Nat.zero_mul, Nat.add_zero] at endp clean
  rw [h.loaded.ready.firstFree, Int.toNat_natCast] at endp
  refine ⟨x, z, h, k ▸ h.phase.law, out.protectedInput.input.rank, ?_, ?_,
    h.phase.time_public h.loaded.pc, clean⟩
  · rw [out.prepared.common, d]; rfl
  · rw [h.loaded.ready.firstFree]; exact endp

private theorem single {c : Schedule} {B : Basis 1 0} {t : Fin 1 → ℚ}
    {x z : State} {p : ℕ} (h : Client c B t (fixed c) x z)
    (out : Result c B t x.mem p (p+1) z.mem) (den : Twice.inputDen B t = 1) :
    run (fixed c) 61 x = PMF.pure z ∧ z.mem 220 = 1 ∧
      z.mem p = GramScale.rhs B t 0 ∧ z.mem (p+1) = GramScale.rhs B t 0 ∧
      Guest.Clean (p+2) z.mem :=
  ⟨h.phase.law, by rw [out.prepared.common, den]; rfl, out.prepared.left 0, out.rhs 0, out.clean⟩

/-- A long field in isolation. The negative integer has k+1 magnitude
bits and is copied intact even when the rank test rejects immediately. -/
theorem long_word (c : Schedule) (B : Basis 1 0) (k : ℕ) :
    let t : Fin 1 → ℚ := fun _ => ((-((2^k : ℕ) : ℤ) : ℤ) : ℚ)
    let L := (cvpBits B t).length
    let p := free L 1 0
    L = 2*k+14 ∧ ∃ x z, Client c B t (fixed c) x z ∧
      run (fixed c) 61 x = PMF.pure z ∧ z.mem 220 = 1 ∧
      z.mem p = -((2^k : ℕ) : ℤ) ∧ z.mem (p+1) = -((2^k : ℕ) : ℤ) ∧
      bits (z.mem (p+1)) = k+1 ∧ z.time ≤ x.time + fee L ∧ Guest.Clean (p+2) z.mem := by
  intro t L p
  have word : Wire.fractionLength (t 0) = 2*k+8 := by
    rw [Wire.fractionLength_eq]
    simp [t, Nat.size_pow, show Nat.size 1 = 1 by decide]
    omega
  have len : L = 2*k+14 := by
    unfold L
    rw [Wire.cvpBits_length]
    simp [word, show Nat.size 1 = 1 by decide]
    omega
  obtain ⟨x, z, h⟩ := fixed_placed (c := c) B t (by omega) (At.self (fixed c))
  have den : Twice.inputDen B t = 1 := by
    rw [Twice.inputDen_eq]
    simp [CVPBase.Distance.denominator, t]
  have val : GramScale.rhs B t 0 = -((2^k : ℕ) : ℤ) := by
    rw [GramScale.rhs, den]
    simp [CVPBase.Distance.clear, t]
  obtain ⟨law, acc, orig, copy, clean⟩ := single (p := p) h h.result den
  rw [val] at orig copy
  refine ⟨len, x, z, h, law, acc, orig, copy, ?_, h.phase.time_public h.loaded.pc, clean⟩
  rw [copy]
  change (-((2^k : ℕ) : ℤ)).natAbs.size = k+1
  rw [Int.natAbs_neg, Int.natAbs_natCast, Nat.size_pow]

/-- 228 fields cross the public and control registers in the old low
buffer. The last numerator and denominator remain in the high table.
Both integer copies hold the same scaled last target coordinate. -/
theorem long_fields (c : Schedule) (B : Basis 113 0) :
    let t : Fin 113 → ℚ := fun _ => -7/3
    let xs := cvpBits B t
    let v : ℤ := -7 * 3^112
    xs.length = 1600 ∧ ∃ x z, Client c B t (fixed c) x z ∧
      execute (fixed c) xs 29380 = PMF.pure x ∧ run (fixed c) 3421 x = PMF.pure z ∧
      execute (fixed c) xs 32801 = PMF.pure z ∧ z.pc = 261 ∧ z.halted = false ∧
      z.mem 53284 = -7 ∧ z.mem 53285 = 3 ∧ z.mem 220 = 3^113 ∧
      z.mem 53298 = v ∧ z.mem 53398 = v ∧ z.mem 53511 = v ∧
      z.mem 212 = 53286 ∧ z.mem 215 = 53399 ∧ z.mem 217 = 53512 ∧ Guest.Clean 53512 z.mem := by
  intro t xs v
  have len : (cvpBits B t).length = 1600 := (SafeStart.long_clock c B).1
  have k : SafeStart.fixedTicks c 113 0 (cvpBits B t).length = 29380 := by
    rw [len, SafeStart.fixedTicks, SafeStart.total, (Branch.test_zero c).2.2]
    rfl
  have d : totalTicks c 113 0 (cvpBits B t).length = 32801 := by
    rw [totalTicks, k, ticks_eq]
  obtain ⟨x, z, h⟩ := fixed_placed (c := c) B t (by omega) (At.self (fixed c))
  have den : Twice.inputDen B t = 3^113 := by
    rw [Twice.inputDen_eq]
    have hd : (-7/3 : ℚ).den = 3 := by decide +kernel
    simp [CVPBase.Distance.denominator, t, hd]
  have val (i : Fin 113) : GramScale.rhs B t i = v := by
    rw [GramScale.rhs, den]
    change CVPBase.Distance.clear (3^113) (-7/3) = -7 * 3^112
    decide +kernel
  have input := h.loaded.ready.target_pair 112
  rw [h.loaded.ready.base, len, Int.toNat_natCast] at input
  have num : x.mem 53284 = -7 := input.1.trans (by decide +kernel)
  have deno : x.mem 53285 = 3 := input.2.trans (by decide +kernel)
  have keep (a : ℕ) (lo : 258 ≤ a) (hi : a < 53286) : z.mem a = x.mem a := by
    apply h.phase.exec.frame
    rw [mem_writes, len, show free 1600 113 0 = 53286 by rfl]
    omega
  have out := h.result
  dsimp only at out
  rw [len] at out
  have product := out.prepared.common
  rw [den, Nat.cast_pow] at product
  have first := h.load
  have last := h.law
  rw [k] at first
  rw [d] at last
  refine ⟨len, x, z, h, first, h.phase.law, last, h.pc, h.live,
    (keep _ (by decide) (by decide)).trans num, (keep _ (by decide) (by decide)).trans deno,
    by simpa using product, ?_, ?_, ?_, out.descriptors.dest, out.pointers.columns,
    out.pointers.next, out.clean⟩
  · exact (out.prepared.left 12).trans (val 12)
  · exact (out.prepared.left 112).trans (val 112)
  · exact (out.rhs 112).trans (val 112)

#print axioms empty
#print axioms no_rows
#print axioms long_word
#print axioms long_fields
end Boundary
end CVPRelease.ColumnRAM
