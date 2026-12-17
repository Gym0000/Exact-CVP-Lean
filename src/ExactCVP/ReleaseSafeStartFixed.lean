import ExactCVP.ReleaseSafeStartArms

/-!
# The returning 192-instruction image

The prologues establish actual machine pointers for both arrays. All costs
include the raw loader and the conditional transfer on rejection.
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

variable {m n k : ℕ} {P : Program} {z v : State} {B : Basis m n} {t : Fin m → ℚ}
  {c : Schedule}

/-- The complete fixed execution, retaining the dispatch state for callers
that replace the two prologues with larger continuations. -/
structure Finished (P : Program) (c : Schedule) (B : Basis m n) (t : Fin m → ℚ)
    (k : ℕ) (z v : State) : Prop where
  entry : Public P z c B t mainArm smallArm k
  arm : Continued (inputWindow c B t) (insert ctl armWrites) P z v 192
    (joinTicks (Regime.main c n) 6)
  ready : Ready c B t v.mem
  pointers : Pointers (cvpBits B t).length m n (initialWidth c n) v.mem

theorem fixed_placed (B : Basis m n) (t : Fin m → ℚ) (schedule : 0 < n → 100000 ≤ c.q)
    (place : At P 0 (fixed c)) : ∃ k z v, Finished P c B t k z v := by
  obtain ⟨k, z, h⟩ := start (yes := mainArm) (no := smallArm) B t schedule place
  obtain ⟨v, path, _, ready, ptrs⟩ := h.prologues
  exact ⟨k, z, v, h, path, ready, ptrs⟩

def total (c : Schedule) (n k : ℕ) := k + joinTicks (Regime.main c n) 6

namespace Finished

variable (h : Finished P c B t k z v)
include h

theorem law : run P (total c n k) (init (loadBits (cvpBits B t))) = PMF.pure v :=
  (h.entry.resume _).trans h.arm.span.run

theorem resume (fuel : ℕ) :
    execute P (cvpBits B t) (total c n k + fuel) = run P fuel v := Input.continue_run h.law fuel

theorem steps : total c n k ≤ 30*(cvpBits B t).length + 122 := by
  have := h.entry.steps
  unfold total joinTicks
  split <;> omega

theorem writes : WritePrefix P (init (loadBits (cvpBits B t))) (total c n k)
    (Finset.range (free (cvpBits B t).length m n)) := by
  apply writePrefix_append h.entry.law h.entry.writes
  apply writePrefix_mono h.arm.writes
  intro r hr
  have := (beyond (cvpBits B t).length).1
  simp only [armWrites, Finset.mem_insert, show ctl = 256 from rfl, mem_rg] at hr
  rw [Finset.mem_range, free, F₀]
  omega

theorem time : v.time ≤ timeBound c 192 (cvpBits B t).length := by
  obtain ⟨j, x, y, _, path⟩ := h.entry.stages
  let L := (cvpBits B t).length
  have raw : x.time ≤ 0 + 4736 * (scale c 192 L)^2 := path.loader.time.trans
    (Nat.add_le_add_left (loader_price c (e := 0) (b := 192) (by decide) path.loader.duration) _)
  have span : Span (inputWindow c B t) 192 P x v
      (tailTicks c n (Input.fields B t).length + joinTicks (Regime.main c n) 6) :=
    path.span.join h.arm.span
  have ticks : tailTicks c n (Input.fields B t).length + joinTicks (Regime.main c n) 6 ≤
      77*scale c 192 L := by
    have first : tailTicks c n (Input.fields B t).length ≤ 10*L+77 := path.tail_steps
    have := scale_le c 192 L
    have pos : 4 ≤ L := length_pos B t
    unfold joinTicks
    split <;> omega
  have price : (inputWindow c B t).unit 192 ≤ 1964 * (scale c 192 L)^2 :=
    unit_bound c 192 (fits_input c B t).count
  have cost : v.time ≤ x.time + 151228 * (scale c 192 L)^3 :=
    span.time.trans (Nat.add_le_add_left ((Nat.mul_le_mul price ticks).trans_eq (by ring)) _)
  have := square_le c 192 L
  change v.time ≤ 160000 * (scale c 192 L)^3
  omega

/-- Physical bounds throughout the selected prologue as well as the entry. -/
theorem prefix_bounds {i : ℕ} (early : i ≤ total c n k) {u : State}
    (hu : u ∈ (execute P (cvpBits B t) i).support) :
    let L := (cvpBits B t).length
    u.halted = false ∧ i ≤ 30*L+122 ∧ u.time ≤ timeBound c 192 L ∧
      space u.mem ≤ u.peak ∧ u.peak ≤ budget c 192 L ∧ Guest.Clean (free L m n) u.mem := by
  let xs := cvpBits B t
  let s := init (loadBits xs)
  change u ∈ (run P i s).support at hu
  obtain ⟨r, hr, later⟩ := LinftySVP.Algorithm.run_support_extend P s u early hu
  rw [h.law, PMF.mem_support_pure_iff] at hr
  subst r
  have active : u.halted = false := by
    cases stop : u.halted with
    | false => rfl
    | true =>
      rw [LinftySVP.Algorithm.run_halted _ _ _ stop, PMF.mem_support_pure_iff] at later
      exact (Bool.false_ne_true (h.arm.live.symm.trans (later ▸ stop))).elim
  have time := (FasterSVP.RAM.run_mono _ _ _ _ later).1.trans h.time
  refine ⟨active, early.trans h.steps, time,
    Input.run_wellFormed (LinftySVP.Algorithm.init_wellFormed _) hu, ?_, ?_⟩
  · have peak := LinftySVP.Algorithm.peak_le_input_plus_twice_time _ _ (loadBits xs) _ hu
    have space0 : space (loadBits xs) ≤ 3 * (scale c 192 xs.length)^3 :=
      (LinftySVP.Algorithm.space_loadBits_le xs).trans (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (scale_le c 192 xs.length) 2).trans (square_le c 192 xs.length)))
    change u.time ≤ 160000 * (scale c 192 xs.length)^3 at time
    change u.peak ≤ 320003 * (scale c 192 xs.length)^3
    omega
  · intro p hp
    have outside : p ∉ Finset.range (free (cvpBits B t).length m n) := by
      rw [Finset.mem_range]; omega
    exact (h.writes.frame i early u hu p outside).trans
      (((h.writes.frame _ le_rfl v (by rw [h.law]; simp)) p outside).symm.trans (h.ready.clean p hp))

theorem arrays : WordsAt v.mem (v.mem 208).toNat (RSA.RAM.Lib.qm B) ∧
    WordsAt v.mem (v.mem 209).toNat (Spec.fractions (List.ofFn t)) := by
  have arrays := h.ready.arrays
  rw [h.ready.base, Int.toNat_natCast] at arrays
  rw [h.pointers.matrix, h.pointers.target, Int.toNat_natCast, Int.toNat_natCast]
  exact arrays

end Finished

end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.total
#print axioms CVPRelease.SafeStart.fixed_placed
#print axioms CVPRelease.SafeStart.Finished.time
#print axioms CVPRelease.SafeStart.Finished.prefix_bounds
#print axioms CVPRelease.SafeStart.Finished.arrays
#print axioms CVPRelease.SafeStart.Finished.resume
