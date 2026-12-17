import ExactCVP.ReleaseSafeStartPrefix
import ExactCVP.ReleaseSafeStartBoundary

/-!
# Exact physical observation times

The clock is a function only of the schedule, shape and bit length, even
on a rectangular input with no rows. The intermediate observations refer
to the same host and the same initial state as the dispatch itself.
-/

namespace CVPRelease.SafeStart

open LinftySVP.Algorithm (Program State Memory Instr bits addressBits run loadBits init execute
  WellFormed space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (WordsAt PrefixIn rg)
open RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)

variable {m n k i : ℕ} {P : Program} {s z v : State} {B : Basis m n} {t : Fin m → ℚ}
  {c : Schedule} {yes no : Text}

/-- The exact common return clock of the two concrete prologues. -/
def fixedTicks (c : Schedule) (m n L : ℕ) := total c n (entryTicks c m n L)

theorem start_exact (B : Basis m n) (t : Fin m → ℚ) (schedule : 0 < n → 100000 ≤ c.q)
    (place : At P 0 (program c yes no)) :
    ∃ z, Public P z c B t yes no (entryTicks c m n (cvpBits B t).length) := by
  obtain ⟨k, z, h⟩ := start B t schedule place
  exact ⟨z, h.exact_ticks ▸ h⟩

/-- At the actual loader clock, the parsed table and tape are intact.
After setup and i complete rounds, the first i high cells match the source. -/
theorem Public.breakpoint (h : Public P z c B t yes no k) (hi : i ≤ (Input.fields B t).length) :
    let xs := cvpBits B t
    let j := loaderTicks xs.length (Input.fieldCount m n)
    ∃ x y, Input.Loaded P xs [] (Input.fields B t) j x ∧
      execute P xs (j+moveTicks i) = PMF.pure y ∧ y.halted = false ∧
      y.pc = (if i < (Input.fields B t).length then 93 else 99) ∧
      Cursor xs.length (Input.fields B t) i y.mem ∧
      CVPBase.RAM.Relocate.Saved xs y.mem ∧
      (∀ p, 30 ≤ p → p < a xs.length → y.mem p = x.mem p) ∧
      (∀ r < i, y.mem (a xs.length+r) = x.mem (30+r)) := by
  intro xs j
  obtain ⟨l, x, _, _, f⟩ := h.stages
  have clock : l = j := by rw [f.clock, Input.fields_length]
  subst l
  have more := h.place.right
  rw [Input.code_length] at more
  have pc : x.pc = 88 := f.loader.pc
  have here : At P x.pc (moveCode x.pc) := by rw [pc]; exact more.left
  obtain ⟨y, path, cur, out⟩ := move_prefix (fits_input c B t) f.counters f.loader.words
    f.loader.result.count (nonempty B t) f.loader.live here le_rfl hi
  have mem : y ∈ (run P (moveTicks i) x).support := by rw [path.span.run]; simp
  have keep := path.protected le_rfl mem
  rw [pc] at out
  refine ⟨x, y, f.loader, (f.loader.resume _).trans path.span.run, path.live, out, cur,
    path.tape f.original.saved le_rfl mem, keep, fun r hr => (cur.copied r hr).trans ?_⟩
  have := (fits_input c B t).gap
  exact keep (30+r) (by omega) (by omega)

/-- No existential choice of duration is needed at either live handoff. -/
theorem fixed_exact (B : Basis m n) (t : Fin m → ℚ) (schedule : 0 < n → 100000 ≤ c.q)
    (place : At P 0 (fixed c)) :
    let xs := cvpBits B t
    let k := entryTicks c m n xs.length
    let d := fixedTicks c m n xs.length
    ∃ z v, Finished P c B t k z v ∧
      execute P xs k = PMF.pure z ∧ z.pc = (if Regime.main c n then 186 else 178) ∧
      execute P xs d = PMF.pure v ∧ v.pc = 192 ∧ v.halted = false ∧
      ∀ fuel, execute P xs (d+fuel) = run P fuel v := by
  intro xs k d
  obtain ⟨j, z, v, h⟩ := fixed_placed B t schedule place
  have eq : j = k := h.entry.exact_ticks
  subst j
  exact ⟨z, v, h, h.entry.execute_eq, h.entry.pc, h.law, h.arm.pc, h.arm.live, h.resume⟩

/-- Zero rows exercise the short raw input path without any loop iterations
in the loader's high tape copy. The two integer fields still take 12 copy steps. -/
theorem empty_clock (c : Schedule) (B : Basis 0 0) (t : Fin 0 → ℚ) :
    ∃ z v, Finished (fixed c) c B t 128 z v ∧
      execute (fixed c) (cvpBits B t) 128 = PMF.pure z ∧ z.pc = 178 ∧
      execute (fixed c) (cvpBits B t) 136 = PMF.pure v ∧ v.pc = 192 := by
  obtain ⟨z, v, h, first, pc, last, out, _⟩ := fixed_exact B t (by omega)
    (LinftySVP.Algorithm.Structured.At.self (fixed c))
  have len : (cvpBits B t).length = 4 := Wire.cvpBits_zero_rows_length B t
  have k : entryTicks c 0 0 (cvpBits B t).length = 128 := by rw [len]; rfl
  have d : fixedTicks c 0 0 (cvpBits B t).length = 136 := by
    rw [fixedTicks, k, total, (Branch.test_zero c).2.2]
    rfl
  rw [k] at h first
  rw [d] at last
  rw [(Branch.test_zero c).2.2] at pc
  exact ⟨z, v, h, first, pc, last, out⟩

/-- A 1600-bit signed input crossing the full bank, including the actual
return clocks and the first untouched address after the last denominator. -/
theorem long_clock (c : Schedule) (B : Basis 113 0) :
    let t : Fin 113 → ℚ := fun _ => -7/3
    let xs := cvpBits B t
    xs.length = 1600 ∧ ∃ z v, Finished (fixed c) c B t 29372 z v ∧
      execute (fixed c) xs 29372 = PMF.pure z ∧ execute (fixed c) xs 29380 = PMF.pure v ∧
      v.mem 203 = 53058 ∧ v.mem 206 = 53286 ∧ v.mem 53284 = -7 ∧ v.mem 53285 = 3 ∧
      Guest.Clean 53286 v.mem := by
  intro t xs
  have len : (cvpBits B t).length = 1600 := by
    have word : Wire.fractionLength (-7/3) = 14 := by
      rw [Wire.fractionLength_eq]
      norm_num
      decide
    rw [Wire.cvpBits_length]
    simp [t, word, show Nat.size 113 = 7 by decide]
  obtain ⟨k, z, v, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, num, den, zero⟩ :=
    long_collision c B
  have clock := h.entry.exact_ticks
  rw [len] at clock
  change k = 29372 at clock
  rw [clock] at h
  have last : total c 0 29372 = 29380 := by
    rw [total, (Branch.test_zero c).2.2]
    rfl
  have law := h.law
  rw [last] at law
  rw [len] at num den zero
  refine ⟨len, z, v, h, h.entry.execute_eq, law, ?_, ?_, num, den, zero⟩
  · rw [h.ready.base, len]; rfl
  · rw [h.ready.firstFree, len]; rfl

end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.fixedTicks
#print axioms CVPRelease.SafeStart.start_exact
#print axioms CVPRelease.SafeStart.Public.breakpoint
#print axioms CVPRelease.SafeStart.fixed_exact
#print axioms CVPRelease.SafeStart.empty_clock
#print axioms CVPRelease.SafeStart.long_clock
