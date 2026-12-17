import ExactCVP.ReleaseNetFrontBoundary

/-! # Concrete physical tests over arbitrary initial register contents -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm renaming Program → RAMProgram, State → RAMState, Instr → RAMInstr,
  run → ramRun, step → ramStep, space → ramSpace, bits → ramBits, addressBits → addrBits,
  instructionCost → ramCost, deterministicState → nextState
open LinftySVP.Algorithm.Structured renaming fragment → ramFragment
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.NetFront
open NetTape (Bits Tape binBits unpack)

namespace Boundary

variable {m : LinftySVP.Algorithm.Memory} {p n H : ℕ} {x : Tape n H}

private theorem tags_exist (m : LinftySVP.Algorithm.Memory) (p : ℕ) (bs : List Bool) :
    ∃ z, Pilot.B.Tagged z p bs ∧ SameOutside (rg p bs.length) m z := by
  induction bs generalizing m p with
  | nil => exact ⟨m, fun i => Fin.elim0 i, SameOutside.refl _ _⟩
  | cons b bs ih =>
    obtain ⟨z, tagged, fr⟩ := ih (m.update p (Pilot.B.tag b)) (p+1)
    refine ⟨z, Pilot.B.drawTagged_cons.mpr ⟨?_, tagged⟩, ?_⟩
    · rw [fr p (by simp)]
      simp
    · rw [List.length_cons, rg_succ_front]
      exact (SameOutside.update_singleton m p (Pilot.B.tag b)).union_trans fr

/-- Nonvacuous test fixture. There is an entry that agrees with any chosen
old memory at every writable address, including the control cell. -/
theorem fixture (old : LinftySVP.Algorithm.Memory) (x : Tape n H) (p : ℕ)
    (away : ∀ j < NetTape.length n H, p+j ∉ writes)
    (sep : ∀ j < NetTape.length n H, p+j ∉ rg 210 3) :
    ∃ m, Entry m p x ∧ ∀ a ∈ writes, m a = old a := by
  let initial := ((old.update 210 n).update 211 H).update 212 p
  obtain ⟨m, tags, fr⟩ := tags_exist initial p (List.ofFn x)
  rw [List.length_ofFn] at fr
  have outside (a : ℕ) (ha : a ∈ rg 210 3 ∨ a ∈ writes) : a ∉ rg p (NetTape.length n H) := by
    intro h
    rw [mem_rg] at h
    have hs := sep (a-p) (by omega)
    have hw := away (a-p) (by omega)
    rw [Nat.add_sub_of_le h.1] at hs hw
    exact ha.elim hs hw
  refine ⟨m, ⟨?_, ?_, ?_, Draw.tagged_ofFn_iff.mp tags⟩, ?_⟩
  · rw [fr 210 (outside _ (.inl (by simp)))]
    simp [initial, Finsupp.update_apply]
  · rw [fr 211 (outside _ (.inl (by simp)))]
    simp [initial, Finsupp.update_apply]
  · rw [fr 212 (outside _ (.inl (by simp)))]
    simp [initial]
  · intro a ha
    rw [fr a (outside a (.inr ha))]
    rw [mem_writes] at ha
    simp [initial, Finsupp.update_apply, show a ≠ 210 by omega, show a ≠ 211 by omega,
      show a ≠ 212 by omega]

/-- Bins 01 and 10. The selected offset has ones at positions 0, 2 and
16. The next bit, the entire residue and the sign are ones. Magnitude 10. -/
def mixed : Tape 1 2 := fun i =>
  i.val == 1 || i.val == 2 || i.val == 4 || i.val == 6 || (20 ≤ i.val && i.val ≤ 42)

/-- The largest valid first bin, a zero second bin and an empty reservation.
The positive sign is followed by two ignored ones. -/
def upperZero : Tape 0 2 := fun i =>
  i.val == 0 || (4 ≤ i.val && i.val != 22)

def allOnes : Tape 0 0 := fun _ => true
def leftBad : Tape 0 2 := fun i => decide (i.val < 2)
def rightBad : Tape 0 2 := fun i => i.val == 2 || i.val == 3

theorem mixed_values : u mixed = 1 ∧ v mixed = 2 ∧ modulus mixed = 212993 ∧
    multiplier mixed = -6 ∧ ticks mixed = 419 := by decide

theorem upper_values : u upperZero = 2 ∧ v upperZero = 0 ∧ modulus upperZero = 524287 ∧
    multiplier upperZero = 1 ∧ ticks upperZero = 404 := by decide

theorem ones_values : u allOnes = 0 ∧ v allOnes = 0 ∧ modulus allOnes = 131071 ∧
    multiplier allOnes = -1 ∧ ticks allOnes = 324 := by decide

theorem bad_values : u leftBad = 3 ∧ v leftBad = 0 ∧ ticks leftBad = 93 ∧
    u rightBad = 0 ∧ v rightBad = 3 ∧ ticks rightBad = 94 := by decide

/-- The asymmetric two-bit words distinguish both bit orders. The gap
from 279 through 298 includes an unused offset bit and 19 residue bits. -/
theorem asymmetric (old : LinftySVP.Algorithm.Memory) :
    ∃ m z, Entry m 258 mixed ∧ (∀ a ∈ writes, m a = old a) ∧
      Ticket.Path (window 258 1 2) writes frontText m z 419 (reads 258 mixed) ∧
      (reads 258 mixed).map Prod.fst = List.range' 258 21 ++ [299,300,301] ∧
      z 213 = 2 ∧ z 214 = 1 ∧ z 215 = 2 ∧ z 220 = 1 ∧ z 221 = 212993 ∧
      z 222 = -6 ∧ z 223 = 280 ∧ z 224 = 19 ∧
      TapeRAM.Resident z 280 (residueBlock mixed) := by
  have away := high_away (n := 1) (H := 2) (p := 258) (by decide)
  obtain ⟨m, e, dirty⟩ := fixture old mixed 258 away (by intro j _; rw [mem_rg]; omega)
  obtain ⟨z, f, r⟩ := front_path (window_bounds away) e
  obtain ⟨hu, hv, hP, ha, cost⟩ := mixed_values
  rw [cost] at f
  have out := r.good (by omega)
  refine ⟨m, z, e, dirty, f, ?_, r.size, ?_, ?_, out.active, ?_, out.multiplier.trans ha,
    r.residue, r.reserved, r.resident⟩
  · rw [reads_addresses, ite_eq_left (show u mixed ≤ 2 ∧ v mixed ≤ 2 by omega), hu, hv]
    decide
  · rw [r.left, hu]; rfl
  · rw [r.right, hv]; rfl
  · rw [out.modulus, hP]; rfl

/-- A low tape ends below the descriptor bank. The scalar is much larger
than the address limit, and the empty reservation points to the sign. -/
theorem low_tape (old : LinftySVP.Algorithm.Memory) :
    ∃ m z, Entry m 100 upperZero ∧ (∀ a ∈ writes, m a = old a) ∧
      Ticket.Path (window 100 0 2) writes frontText m z 404 (reads 100 upperZero) ∧
      (reads 100 upperZero).map Prod.fst = List.range' 100 23 ∧
      z 220 = 1 ∧ z 221 = 524287 ∧ z 222 = 1 ∧ z 223 = 122 ∧ z 224 = 0 := by
  have away : ∀ j < NetTape.length 0 2, 100+j ∉ writes := by
    intro j hj
    change j < 25 at hj
    rw [mem_writes]
    omega
  obtain ⟨m, e, dirty⟩ := fixture old upperZero 100 away (by
    intro j hj
    change j < 25 at hj
    rw [mem_rg]
    omega)
  obtain ⟨z, f, r⟩ := front_path (window_bounds away) e
  obtain ⟨hu, hv, hP, ha, cost⟩ := upper_values
  rw [cost] at f
  have out := r.good (by omega)
  refine ⟨m, z, e, dirty, f, ?_, out.active, ?_, out.multiplier.trans ha, r.residue, r.reserved⟩
  · rw [reads_addresses, ite_eq_left (show u upperZero ≤ 2 ∧ v upperZero ≤ 2 by omega), hu, hv]
    decide
  · rw [out.modulus, hP]; rfl

end Boundary

#print axioms Boundary.fixture
#print axioms Boundary.mixed_values
#print axioms Boundary.upper_values
#print axioms Boundary.ones_values
#print axioms Boundary.bad_values
#print axioms Boundary.asymmetric
#print axioms Boundary.low_tape
end CVPRelease.NetFront
