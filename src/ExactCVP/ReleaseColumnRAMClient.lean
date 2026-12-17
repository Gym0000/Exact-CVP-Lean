import ExactCVP.ReleaseColumnRAMBounds

/-!
# Client of the 192-instruction entry

The linked image is fixed before the input, including the phase's jump
targets at PC 192. It stops live at PC 261 in the original host. The
caller may append an arbitrary continuation, including randomized code.
-/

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

variable {m n i : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {P : Program} {r x y z : State} {c : Schedule}

def fixed (c : Schedule) : Program := SafeStart.fixed c ++ code 192

def totalTicks (c : Schedule) (m n L : ℕ) := SafeStart.fixedTicks c m n L + ticks m n

/-- A common polynomial for fuel, time and peak from the raw bit image. -/
def budget (c : Schedule) (L : ℕ) := 321000 * Nat.pow (SafeStart.scale c 192 L) 3

theorem fixed_length (c : Schedule) : (fixed c).length = 261 := by
  rw [fixed, List.length_append, SafeStart.fixed_length, code_length]

theorem deterministic (pc : ℕ) : (code pc).all Pilot.Relay.oldClean = true := rfl

theorem fixed_deterministic (c : Schedule) : (fixed c).all Pilot.Relay.oldClean = true := by
  rw [fixed, List.all_append, SafeStart.fixed_deterministic, deterministic]
  rfl

theorem budget_rate (c : Schedule) : CVP.Parameters.HasRate (fun _ L => budget c L) 0 := by
  apply CVP.Parameters.HasRate.poly (321000 * (SafeStart.scale c 192 0)^3) 3
  intro _ L
  have base : SafeStart.scale c 192 L ≤ SafeStart.scale c 192 0 * (L+1) := by
    unfold SafeStart.scale
    nlinarith
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left 321000 (Nat.pow_le_pow_left base 3)

theorem budget_bounds (c : Schedule) (L : ℕ) :
    64*L+153 ≤ budget c L ∧
    SafeStart.timeBound c 192 L + fee L ≤ budget c L ∧
    SafeStart.budget c 192 L + extraSpace L ≤ budget c L := by
  let S := SafeStart.scale c 192 L
  have size : L+1 ≤ S := SafeStart.scale_le c 192 L
  have linear : S ≤ S^3 := Nat.le_self_pow (by decide) _
  have charge : fee L ≤ 5848*S^3 :=
    (fee_poly L).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 3))
  have spaceBound : extraSpace L ≤ 495*S^3 := by
    have a : 2*L+15 ≤ 15*S := by omega
    have b : 5*L+33 ≤ 33*S := by omega
    exact (Nat.mul_le_mul a b).trans ((show 15*S*(33*S) = 495*S^2 by ring).le.trans
      (Nat.mul_le_mul_left _ (SafeStart.square_le c 192 L)))
  change 64*L+153 ≤ 321000*S^3 ∧ 160000*S^3 + fee L ≤ 321000*S^3 ∧
    320003*S^3 + extraSpace L ≤ 321000*S^3
  omega

structure Client (c : Schedule) (B : Basis m n) (t : Fin m → ℚ)
    (P : Program) (x z : State) : Prop where
  front : ∃ r, SafeStart.Finished P c B t (SafeStart.entryTicks c m n (cvpBits B t).length) r x
  loaded : Ports.Loaded c B t x
  phase : Placed c B t P x z

theorem fixed_placed (B : Basis m n) (t : Fin m → ℚ) (schedule : 0 < n → 100000 ≤ c.q)
    (here : At P 0 (fixed c)) : ∃ x z, Client c B t P x z := by
  have head : At P 0 (SafeStart.fixed c) := here.left
  have tail := here.right
  rw [SafeStart.fixed_length, Nat.zero_add] at tail
  obtain ⟨r, x, front, _, _, law, pc, live, _⟩ := SafeStart.fixed_exact B t schedule head
  have mem : x ∈ (execute P (cvpBits B t) (SafeStart.fixedTicks c m n (cvpBits B t).length)).support :=
    by rw [law]; simp
  have loaded : Ports.Loaded c B t x :=
    ⟨pc, live, (front.prefix_bounds le_rfl mem).2.2.2.1, front.ready, front.pointers⟩
  obtain ⟨z, body, _⟩ := loaded_placed loaded tail
  exact ⟨x, z, ⟨r, front⟩, loaded, body⟩

namespace Client
variable (h : Client c B t P x z)
include h

theorem load :
    execute P (cvpBits B t) (SafeStart.fixedTicks c m n (cvpBits B t).length) = PMF.pure x := by
  obtain ⟨_, f⟩ := h.front
  exact f.law

theorem law :
    execute P (cvpBits B t) (totalTicks c m n (cvpBits B t).length) = PMF.pure z := by
  obtain ⟨_, f⟩ := h.front
  exact (f.resume _).trans h.phase.law

theorem pc : z.pc = 261 := by rw [h.phase.pc, h.loaded.pc]
theorem live : z.halted = false := h.phase.live

theorem resume (fuel : ℕ) :
    execute P (cvpBits B t) (totalTicks c m n (cvpBits B t).length + fuel) = run P fuel z :=
  Input.continue_run h.law fuel

theorem result :
    let p := free (cvpBits B t).length m n
    Result c B t x.mem p (p+(m*n+m)) z.mem := by
  have out := h.phase.result
  dsimp only at out
  rw [h.loaded.ready.firstFree, Int.toNat_natCast] at out
  exact out

theorem ticks_bound :
    totalTicks c m n (cvpBits B t).length ≤ 64*(cvpBits B t).length+153 := by
  obtain ⟨_, f⟩ := h.front
  exact (Nat.add_le_add f.steps (ticks_le (Wire.cvpBits_entry_count B t))).trans (by omega)

theorem time :
    z.time ≤ SafeStart.timeBound c 192 (cvpBits B t).length + fee (cvpBits B t).length := by
  obtain ⟨_, f⟩ := h.front
  exact (h.phase.time_public h.loaded.pc).trans (Nat.add_le_add_right f.time _)

theorem peak :
    z.peak ≤ SafeStart.budget c 192 (cvpBits B t).length + extraSpace (cvpBits B t).length := by
  obtain ⟨_, f⟩ := h.front
  have mem : x ∈ (execute P (cvpBits B t) (SafeStart.fixedTicks c m n (cvpBits B t).length)).support :=
    by rw [h.load]; simp
  obtain ⟨_, _, _, well, price, _⟩ := f.prefix_bounds le_rfl mem
  exact (h.phase.peak_at le_rfl h.phase.exec.member).trans
    (max_le (price.trans (Nat.le_add_right ..)) (Nat.add_le_add_right (well.trans price) _))

theorem saved (shape : 0 < m ∨ n = 0) :
    CVPBase.RAM.Relocate.Saved (cvpBits B t) z.mem := by
  obtain ⟨_, f⟩ := h.front
  exact saved_tape shape (f.saved shape) h.phase.exec.frame

theorem writes :
    WritePrefix P (init (loadBits (cvpBits B t))) (totalTicks c m n (cvpBits B t).length)
      (Finset.range (frontier (cvpBits B t).length m n)) := by
  obtain ⟨_, f⟩ := h.front
  apply writePrefix_append f.law
  · exact writePrefix_mono f.writes (Finset.range_mono (by unfold frontier; omega))
  · apply writePrefix_mono h.phase.exec.writes
    intro a ha
    have := free_high (cvpBits B t).length m n
    rw [Finset.mem_range, frontier]
    rw [mem_writes] at ha
    omega

/-- A bound on every physical word, also valid during the loader. The
stronger linear bound on phase writes is given by Placed.journal. -/
theorem prefix_bounds (hi : i ≤ totalTicks c m n (cvpBits B t).length)
    (hy : y ∈ (execute P (cvpBits B t) i).support) :
    let L := (cvpBits B t).length
    y.halted = false ∧ i ≤ 64*L+153 ∧ y.time ≤ budget c L ∧ WellFormed y ∧
      y.peak ≤ budget c L ∧ Guest.Clean (frontier L m n) y.mem ∧
      ∀ a, bits (y.mem a) ≤ budget c L := by
  let xs := cvpBits B t
  let s := init (loadBits xs)
  change y ∈ (run P i s).support at hy
  obtain ⟨a, ha, later⟩ := LinftySVP.Algorithm.run_support_extend P s y hi hy
  have law : run P (totalTicks c m n xs.length) s = PMF.pure z := h.law
  rw [law, PMF.mem_support_pure_iff] at ha
  subst a
  have live : y.halted = false := by
    cases stop : y.halted with
    | false => rfl
    | true =>
      rw [LinftySVP.Algorithm.run_halted _ _ _ stop, PMF.mem_support_pure_iff] at later
      exact (Bool.false_ne_true (h.live.symm.trans (later ▸ stop))).elim
  have mono := FasterSVP.RAM.run_mono _ _ _ _ later
  have well : space y.mem ≤ y.peak :=
    Input.run_wellFormed (LinftySVP.Algorithm.init_wellFormed _) hy
  have bound := budget_bounds c xs.length
  have peak := mono.2.trans (h.peak.trans bound.2.2)
  refine ⟨live, hi.trans h.ticks_bound, mono.1.trans (h.time.trans bound.2.1), well, peak, ?_, ?_⟩
  · intro p hp
    have away : p ∉ Finset.range (frontier xs.length m n) := by
      rw [Finset.mem_range]; exact Nat.not_lt.mpr hp
    have endmem : z ∈ (run P (totalTicks c m n xs.length) s).support := by rw [law]; simp
    exact (h.writes.frame i hi y hy p away).trans
      ((h.writes.frame _ le_rfl z endmem p away).symm.trans (h.result.clean p hp))
  · intro p
    apply le_trans _ (well.trans peak)
    by_cases hz : y.mem p = 0
    · rw [hz]; exact Nat.zero_le _
    · have mem := Finsupp.mem_support_iff.mpr hz
      have le : addressBits p + bits (y.mem p) + 1 ≤ space y.mem :=
        Finset.single_le_sum (f := fun r => addressBits r + bits (y.mem r) + 1)
          (fun _ _ => Nat.zero_le _) mem
      omega

end Client

#print axioms fixed
#print axioms totalTicks
#print axioms budget
#print axioms fixed_deterministic
#print axioms budget_rate
#print axioms fixed_placed
#print axioms Client.result
#print axioms Client.prefix_bounds
end CVPRelease.ColumnRAM
