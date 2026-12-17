import ExactCVP.ReleaseBatchSetupLocal

/-! Polynomial bounds for the same billed execution, including intermediate
writes, loaded values, indirect addresses and relocated jump destinations. -/
namespace CVPRelease.BatchSetup

open LinftySVP.Algorithm (Memory State Program WellFormed run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis svpBits)
open MatVec (Mat)

variable {x free m r n w l b j t : ℕ} {e : ℤ} {X : Mat m r} {Q : Basis m r}
    {s u v : State} {H S : Program}

open LinftySVP.Algorithm (Instr)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Layered (memoryAddresses pricedAddresses operands AtSteps FitsPrice)

theorem memory_bound {op : Instr} {z : Memory} {hi width : ℕ}
    (h : LinftySVP.WordRAM.Compiler.InstructionBounds hi width z op) :
    ∀ i ∈ memoryAddresses z op, i < hi := by
  cases op <;> simp [LinftySVP.WordRAM.Compiler.InstructionBounds, memoryAddresses] at h ⊢
  all_goals tauto

theorem priced_bound {op : Instr} {z : Memory} {hi width pc : ℕ}
    (h : LinftySVP.WordRAM.Compiler.InstructionBounds hi width z op)
    (mem : op ∈ program pc) : ∀ i ∈ pricedAddresses z op, i ≤ max hi (pc+183) := by
  have lim (i : ℕ) (inMem : i ∈ memoryAddresses z op) : i ≤ max hi (pc+183) :=
    (memory_bound h i inMem).le.trans (le_max_left ..)
  cases op <;> try exact lim
  case jmpPos d target =>
    have dest : target ≤ pc+183 := (jump_range _ _ _ _ mem).2
    simp only [pricedAddresses, List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl)
    · exact lim i (by simp [memoryAddresses])
    · exact dest.trans (le_max_right ..)

namespace Run
variable (h : Run H s u t x free n w e X Q)
include h

theorem time :
    u.time ≤ s.time + price free s.pc m r n (inputWidth e X) (svpBits Q).length := by
  have ht := h.physical.time
  rw [h.pc] at ht
  exact ht

theorem peak : u.peak ≤ s.peak + 2 * (u.time-s.time) :=
  LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed H t s u h.initial h.physical.member

theorem input : inputWidth e X ≤ bits e + w + 1 := inputWidth_le h.handoff.small

theorem budget :
    price free s.pc m r n (inputWidth e X) (svpBits Q).length ≤
      timePoly free.size s.pc.size m r n (bits e + w + 1) :=
  price_bound h.input h.ready.encoded.fits

theorem polynomial :
    u.time ≤ s.time + timePoly free.size s.pc.size m r n (bits e + w + 1) :=
  h.time.trans (Nat.add_le_add_left h.budget _)

theorem fuel : t ≤ tickPoly m r (bits e + w + 1) :=
  h.physical.steps.trans (tick_bound h.input)

theorem space :
    (window free m r n (inputWidth e X) (svpBits Q).length).hi + r ≤
      free + spacePoly m r n (bits e + w + 1) :=
  window_bound h.input h.ready.encoded.fits

theorem frontier : F free m r n (svpBits Q).length + r ≤
    free + spacePoly m r n (bits e + w + 1) :=
  (Nat.add_le_add_right room _).trans h.space

theorem width :
    PrefixBounds H s t (free + spacePoly m r n (bits e + w + 1))
      (widthPoly free.size s.pc.size m r n (bits e + w + 1)) :=
  (h.physical.span (s.pc+183) le_rfl).prefix.mono
    ((Nat.le_add_right ..).trans h.space) (env_le h.input h.ready.encoded.fits)

/-- The compiler envelope bounds direct and indirect memory accesses.
The separate price bound also covers jump targets and *all* operands
including data read by loads, stores and tests. -/
theorem all_prices : AtSteps H t s
    (FitsPrice (addressPoly free.size s.pc.size m r n (bits e + w + 1))
      (timePoly free.size s.pc.size m r n (bits e + w + 1))) := by
  intro j hj v hv running op fetch
  have addr := priced_bound (h.width _ hj v hv running op fetch) (h.fetch hj hv fetch)
  exact ⟨fun i hi => Nat.size_le.mp ((Nat.size_le_size (addr i hi)).trans (address_bound ..)),
    KernelRAM.operands_bound h.physical.law h.physical.live h.polynomial hj hv fetch⟩

/-- An arbitrary old scratch value can be large. Every change of value is bounded. -/
theorem transient (hj : j ≤ t) (hv : v ∈ (run H j s).support) :
    let T := timePoly free.size s.pc.size m r n (bits e + w + 1)
    v.time ≤ s.time + T ∧ v.peak ≤ s.peak + 2*T ∧
      ∀ i, v.mem i = s.mem i ∨ bits (v.mem i) ≤ T := by
  intro T
  have word := QueryRAM.prefix_word h.physical.law h.polynomial hj hv
  have time : v.time ≤ s.time + T := (word 0).1
  have peak := LinftySVP.Algorithm.peak_le_initial_plus_twice_elapsed H j s v h.initial hv
  exact ⟨time, by omega, fun i => (word i).2⟩

end Run

#print axioms Run.time
#print axioms Run.peak
#print axioms Run.polynomial
#print axioms Run.space
#print axioms Run.width
#print axioms Run.all_prices
#print axioms Run.transient

end CVPRelease.BatchSetup
