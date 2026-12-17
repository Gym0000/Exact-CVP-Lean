import ExactCVP.ReleaseSafeStartEntry

/-!
# Physical time and sparse peak from the public input

The local code endpoint prices absolute jump targets. The length of an
unrelated host suffix never appears. The only schedule terms in the bounds
are the two binary lengths.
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

variable {m n b e L N j k : ℕ} {P : Program} {s z : State} {B : Basis m n}
  {t : Fin m → ℚ} {c : Schedule} {yes no : Text}

def scale (c : Schedule) (b L : ℕ) :=
  L + ScalarBounds.bits c.q + ScalarBounds.bits c.h + ScalarBounds.bits b + 1

def timeBound (c : Schedule) (b L : ℕ) := 160000 * Nat.pow (scale c b L) 3

/-- One polynomial bounds fuel, time and sparse peak for a public entry. -/
def budget (c : Schedule) (b L : ℕ) := 320003 * Nat.pow (scale c b L) 3

theorem scale_eq (c : Schedule) (b L : ℕ) :
    scale c b L = L + c.q.size + c.h.size + b.size + 1 := by
  simp only [scale, ScalarBounds.bits_eq_size]

theorem scale_le (c : Schedule) (b L : ℕ) : L+1 ≤ scale c b L := by unfold scale; omega

theorem budget_rate (c : Schedule) (b : ℕ) :
    CVP.Parameters.HasRate (fun _ L => budget c b L) 0 := by
  apply CVP.Parameters.HasRate.poly (320003 * (scale c b 0)^3) 3
  intro _ L
  have base : scale c b L ≤ scale c b 0 * (L+1) := by
    unfold scale
    nlinarith
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left 320003 (Nat.pow_le_pow_left base 3)

theorem loader_price (c : Schedule) (before : e+88 ≤ b) (duration : j ≤ 20*L+37) :
    j * CVPBase.IntegerInput.rate e L L ≤ 4736 * (scale c b L)^2 := by
  have pc := Nat.size_le_size before
  have bitsL : L.size ≤ L := Nat.size_le.mpr Nat.lt_two_pow_self
  have steps : j ≤ 37 * scale c b L := by have := scale_le c b L; omega
  have price : CVPBase.IntegerInput.rate e L L ≤ 128 * scale c b L := by
    rw [CVPBase.IntegerInput.rate, scale_eq]
    omega
  exact (Nat.mul_le_mul steps price).trans_eq (by ring)

theorem address_width (c : Schedule) (b : ℕ) (fit : N ≤ L) :
    addressBits (max (F₀ L N) b) ≤ 9 * scale c b L := by
  change (max (F₀ L N) b).size ≤ _
  have small : (F₀ L N).size ≤ L+9 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    have : L < 2^L := Nat.lt_two_pow_self
    unfold F₀ a
    omega
  rw [scale_eq]
  rcases le_total (F₀ L N) b with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

theorem unit_bound (c : Schedule) (b : ℕ) (fit : N ≤ L) :
    (window c L N).unit b ≤ 1964 * (scale c b L)^2 := by
  have addr := address_width c b fit
  have word : ((window c L N).env b).width + 1 ≤ 44 * scale c b L := by
    change 8*L + ScalarBounds.bits c.q + ScalarBounds.bits c.h + 32 +
      addressBits (max (F₀ L N) b) + 2 + 1 ≤ _
    unfold scale at *
    omega
  have linear : 1 + 3 * addressBits (max (F₀ L N) b) ≤ 28 * (scale c b L)^2 := by
    have pos : 1 ≤ scale c b L := by have := scale_le c b L; omega
    have sq : scale c b L ≤ (scale c b L)^2 := Nat.le_self_pow (by decide) _
    omega
  exact (Nat.add_le_add linear (Nat.pow_le_pow_left word 2)).trans_eq (by ring)

theorem tail_price (c : Schedule) (b : ℕ) (fit : N ≤ L) (dur : k ≤ 10*L+77) :
    (window c L N).unit b * k ≤ 151228 * (scale c b L)^3 := by
  have bound : k ≤ 77 * scale c b L := by have := scale_le c b L; omega
  exact (Nat.mul_le_mul (unit_bound c b fit) bound).trans_eq (by ring)

theorem square_le (c : Schedule) (b L : ℕ) : (scale c b L)^2 ≤ (scale c b L)^3 :=
  Nat.pow_le_pow_right (by have := scale_le c b L; omega) (by decide)

namespace Entry

variable (h : Entry P s z c B t yes no k)
include h

/-- Actual elapsed time is charged from the original state, with a
separate allowance for the incoming host clock. -/
theorem time : z.time ≤ s.time + timeBound c (endPC s.pc yes no) (cvpBits B t).length := by
  obtain ⟨j, x, y, _, path⟩ := h.stages
  let b := endPC s.pc yes no
  let L := (cvpBits B t).length
  have raw := path.loader.time.trans (Nat.add_le_add_left
    (loader_price c (show s.pc + 88 ≤ b by unfold b endPC; omega) path.loader.duration) _)
  have rest := path.span.time.trans (Nat.add_le_add_left
    (tail_price c b (fits_input c B t).count path.tail_steps) _)
  have := square_le c b L
  change z.time ≤ s.time + 160000 * (scale c b L)^3
  dsimp only [L] at this ⊢
  omega

theorem peak_elapsed : z.peak ≤ max s.peak (space s.mem) + 2 * (z.time - s.time) := by
  obtain ⟨j, x, y, _, path⟩ := h.stages
  have raw := path.loader.peak
  have hx : x ∈ (run P j s).support := by rw [path.loader.law]; simp
  have hz : z ∈ (run P (tailTicks c n (Input.fields B t).length) x).support := by
    rw [path.span.run]; simp
  have := (FasterSVP.RAM.run_mono _ _ _ _ hx).1
  have := (FasterSVP.RAM.run_mono _ _ _ _ hz).1
  have := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed _ _ _ _ path.loader.well hz
  omega

theorem peak : z.peak ≤ s.peak + budget c (endPC s.pc yes no) (cvpBits B t).length := by
  let b := endPC s.pc yes no
  let L := (cvpBits B t).length
  have initial : space s.mem ≤ 3 * (scale c b L)^3 := by
    rw [h.input]
    exact (LinftySVP.Algorithm.space_loadBits_le _).trans
      (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (scale_le c b L) 2).trans (square_le c b L)))
  have time : z.time ≤ s.time + 160000 * (scale c b L)^3 := h.time
  have := h.peak_elapsed
  change z.peak ≤ s.peak + 320003 * (scale c b L)^3
  omega

/-- Every supported prefix is live and has no greater charged counters.
The statement also applies to callers with an unnormalized incoming peak. -/
theorem prefix_mono {i : ℕ} (early : i ≤ k) {v : State} (hv : v ∈ (run P i s).support) :
    v.halted = false ∧ v.time ≤ z.time ∧ v.peak ≤ z.peak := by
  obtain ⟨u, hu, later⟩ := LinftySVP.Algorithm.run_support_extend P s v early hv
  rw [h.law, PMF.mem_support_pure_iff] at hu
  subst u
  refine ⟨?_, FasterSVP.RAM.run_mono _ _ _ _ later⟩
  cases stop : v.halted with
  | false => rfl
  | true =>
    rw [LinftySVP.Algorithm.run_halted _ _ _ stop, PMF.mem_support_pure_iff] at later
    exact (Bool.false_ne_true (h.live.symm.trans (later ▸ stop))).elim

end Entry

end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.scale
#print axioms CVPRelease.SafeStart.timeBound
#print axioms CVPRelease.SafeStart.budget
#print axioms CVPRelease.SafeStart.budget_rate
#print axioms CVPRelease.SafeStart.unit_bound
#print axioms CVPRelease.SafeStart.Entry.time
#print axioms CVPRelease.SafeStart.Entry.peak
#print axioms CVPRelease.SafeStart.Entry.prefix_mono
