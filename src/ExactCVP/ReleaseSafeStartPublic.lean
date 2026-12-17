import ExactCVP.ReleaseSafeStartBounds

/-!
# Public execution, including arbitrary observations and continuation fuel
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

variable {m n k i : ℕ} {P : Program} {s z v : State} {B : Basis m n}
  {t : Fin m → ℚ} {c : Schedule} {yes no : Text}

abbrev Public (P : Program) (z : State) (c : Schedule) (B : Basis m n) (t : Fin m → ℚ)
    (yes no : Text) (k : ℕ) :=
  Entry P (init (loadBits (cvpBits B t))) z c B t yes no k

/-- The state at the selected entry has not executed any part of that arm. -/
theorem start (B : Basis m n) (t : Fin m → ℚ) (schedule : 0 < n → 100000 ≤ c.q)
    (place : At P 0 (program c yes no)) :
    ∃ k z, Public P z c B t yes no k :=
  entry_placed (s := init (loadBits (cvpBits B t))) B t schedule place rfl rfl

namespace Public

variable (h : Public P z c B t yes no k)
include h

theorem execute_eq : execute P (cvpBits B t) k = PMF.pure z := h.law

theorem execute_add (fuel : ℕ) : execute P (cvpBits B t) (k+fuel) = run P fuel z :=
  h.resume fuel

theorem cost : z.time ≤ timeBound c (endPC 0 yes no) (cvpBits B t).length ∧
    z.peak ≤ budget c (endPC 0 yes no) (cvpBits B t).length := by
  let b := endPC 0 yes no
  let L := (cvpBits B t).length
  have time : z.time ≤ 0 + timeBound c b L := h.time
  rw [Nat.zero_add] at time
  refine ⟨time, ?_⟩
  have peak := LinftySVP.Algorithm.peak_le_input_plus_twice_time P k (loadBits (cvpBits B t)) z
    (by rw [h.law]; simp)
  have initSpace : space (loadBits (cvpBits B t)) ≤ 3 * (scale c b L)^3 :=
    (LinftySVP.Algorithm.space_loadBits_le _).trans
      (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (scale_le c b L) 2).trans (square_le c b L)))
  change z.time ≤ 160000 * (scale c b L)^3 at time
  change z.peak ≤ 320003 * (scale c b L)^3
  omega

/-- All prefixes, including the raw loader and the last dispatch instruction,
respect the live-state, fuel, charge, sparse space, frame and zero-tail bounds. -/
theorem prefix_bounds (hi : i ≤ k) (hv : v ∈ (execute P (cvpBits B t) i).support) :
    let L := (cvpBits B t).length
    let b := endPC 0 yes no
    v.halted = false ∧ i ≤ 30*L+114 ∧ v.time ≤ timeBound c b L ∧
      space v.mem ≤ v.peak ∧ v.peak ≤ budget c b L ∧
      SameOutside (Finset.range (free L m n)) (loadBits (cvpBits B t)) v.mem ∧
      Guest.Clean (free L m n) v.mem := by
  change v ∈ (run P i (init (loadBits (cvpBits B t)))).support at hv
  obtain ⟨active, time, peak⟩ := h.prefix_mono hi hv
  exact ⟨active, hi.trans h.steps, time.trans h.cost.1,
    Input.run_wellFormed (LinftySVP.Algorithm.init_wellFormed _) hv, peak.trans h.cost.2,
    h.writes.frame i hi v hv, h.clean_at hi hv⟩

/-- At the public origin, the first state coincides with the host's original
loader run and also exposes the compiled count block at PC 86. -/
theorem loader_split :
    ∃ j x y, k = j + tailTicks c n (Input.fields B t).length ∧
      Input.Loaded P (cvpBits B t) [] (Input.fields B t) j x ∧
      Input.Counted P (cvpBits B t) (Input.fields B t) j x ∧
      Stages P (init (loadBits (cvpBits B t))) x y z c B t yes no j := by
  obtain ⟨j, x, y, clock, path⟩ := h.stages
  have here : At P 0 Input.loader := h.place.left
  have eq : P.take 88 = Input.loader := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < 88
    · rw [List.getElem?_take_of_lt hi]
      simpa only [Nat.zero_add] using here i (by rw [Input.loader_length]; exact hi)
    · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
        List.getElem?_eq_none (by rw [Input.loader_length]; omega)]
  have short : Input.Loaded (P.take 88) (cvpBits B t) [] (Input.fields B t) j x := path.cut
  rw [eq] at short
  exact ⟨j, x, y, clock, path.loader, Input.count_in_loader short (fits_input c B t).count here, path⟩

end Public
end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.start
#print axioms CVPRelease.SafeStart.Public.cost
#print axioms CVPRelease.SafeStart.Public.prefix_bounds
#print axioms CVPRelease.SafeStart.Public.loader_split
