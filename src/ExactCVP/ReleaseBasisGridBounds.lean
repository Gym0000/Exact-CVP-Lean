import ExactCVP.ReleaseBasisGridPlaced

/-! # Space and local operand bounds for arbitrary incoming counters -/

namespace CVPRelease.BasisGrid

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A : Basis m n} {t : Fin m → ℚ}
    {s u v : Memory} {W : Window}

open LinftySVP.Algorithm (Instr space run_add run_one)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

variable {P : Program} {x z q : State} {j k : ℕ}

theorem within_allocation (lay : Layout L m n a) (hn : 0 < n) (hg : g ≤ w) :
    writes a m n g ⊆ Finset.range 257 ∪ rg a.free (extra m n w) := by
  intro i hi
  rw [Finset.mem_union, Finset.mem_range, mem_rg, ← frontier_eq]
  have limit := frontier_mono a m n hg
  by_contra miss
  exact outside lay hn (g := g) (i := i) (by unfold Protected; omega) hi

theorem cells (lay : Layout L m n a) (hn : 0 < n) (hg : g ≤ w) :
    (writes a m n g).card ≤ 257 + extra m n w := by
  apply (Finset.card_le_card (within_allocation lay hn hg)).trans
  apply (Finset.card_union_le ..).trans
  simp [rg]

theorem address_cap (lay : Layout L m n a) (hn : 0 < n) (hg : g ≤ w)
    (i : ℕ) (hit : i ∈ writes a m n g) : i ≤ frontier a m n w := by
  have up := within_allocation lay hn hg hit
  rw [Finset.mem_union, Finset.mem_range, mem_rg, ← frontier_eq] at up
  have lo : 257 < frontier a m n w := (grid_high lay).trans_le (Nat.le_add_right ..)
  omega

def spacePoly (m n w f p : ℕ) :=
  (257 + extra m n w) * (addrPoly m n w f p + timePoly m n w f p + 1)

theorem priced_bound {op : Instr} {hi b pc : ℕ}
    (fit : LinftySVP.WordRAM.Compiler.InstructionBounds hi b s op)
    (mem : op ∈ program pc) : ∀ i ∈ pricedAddresses s op, i ≤ max hi (pc+347) := by
  have limit (i : ℕ) (access : i ∈ memoryAddresses s op) : i ≤ max hi (pc+347) :=
    (BatchSetup.memory_bound fit i access).le.trans (le_max_left ..)
  cases op <;> try exact limit
  case jmpPos d target =>
    have dest : target ≤ pc+347 := (BatchSetup.jump_range _ _ _ _ mem).2
    simp only [pricedAddresses, List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl)
    · exact limit i (by simp [memoryAddresses])
    · exact dest.trans (le_max_right ..)

namespace Execution
variable (h : Execution P x z k c L a X y D A t w)
include h

theorem fetch {op : Instr} (hj : j < k) (hq : q ∈ (run P j x).support)
    (read : P[q.pc]? = some op) : op ∈ program x.pc := by
  obtain ⟨lo, hi⟩ := h.inside hj hq
  have site := h.site (q.pc-x.pc) (by rw [length]; omega)
  rw [Nat.add_sub_of_le lo, read] at site
  exact List.mem_of_getElem? site.symm

/-- Covers relocated branch targets and loaded data as well as source registers. -/
theorem prices : AtSteps P k x
    (FitsPrice (addrPoly m n w a.free.size x.pc.size) (timePoly m n w a.free.size x.pc.size)) := by
  intro i hi v hv live op read
  have cap := priced_bound (h.bounds i hi v hv live op read) (h.fetch hi hv read)
  exact ⟨fun d hd => Nat.size_le.mp ((Nat.size_le_size (cap d hd)).trans (address_bound ..)),
    KernelRAM.operands_bound h.law h.live h.polynomial hi hv read⟩

theorem local_bounds :
    PrefixBounds P x k (a.free + extra m n w)
      (width m n w + addrPoly m n w a.free.size x.pc.size + 2) := by
  rw [← frontier_eq]
  exact h.bounds.mono le_rfl (Nat.add_le_add_right
    (Nat.add_le_add le_rfl (address_bound ..)) _)

theorem space_at (hj : j ≤ k) (hq : q ∈ (run P j x).support) :
    space q.mem ≤ space x.mem + spacePoly m n w a.free.size x.pc.size := by
  have words := (h.prefix_at hj hq).2.2.2.2
  have frame := h.physical.frame_at hj hq
  have high : addressBits (frontier a m n w) ≤ addrPoly m n w a.free.size x.pc.size :=
    (Nat.size_le_size (le_max_left _ (x.pc+347))).trans (address_bound ..)
  have size := cells h.start.layout h.start.pos h.start.bound
  apply (DenomRAM.space_frame frame (address_cap h.start.layout h.start.pos h.start.bound)
    words).trans
  unfold spacePoly
  gcongr

/-- An incoming peak counter below the size of live memory is allowed. -/
theorem peak_at (hj : j ≤ k) (hq : q ∈ (run P j x).support) :
    q.peak ≤ max x.peak (space x.mem + spacePoly m n w a.free.size x.pc.size) := by
  induction j generalizing q with
  | zero =>
    obtain rfl : q = x := (PMF.mem_support_pure_iff _ _).mp hq
    exact le_max_left ..
  | succ j ih =>
    have liveSpace := h.space_at hj hq
    rw [run_add] at hq
    obtain ⟨u,hu,step⟩ := (PMF.mem_support_bind_iff ..).mp hq
    rw [run_one] at step
    exact (DenomRAM.step_peak step).trans
      (max_le (ih (Nat.le_of_succ_le hj) hu) (liveSpace.trans (le_max_right ..)))

theorem peak_bound :
    z.peak ≤ max x.peak (space x.mem + spacePoly m n w a.free.size x.pc.size) :=
  h.peak_at le_rfl (by rw [h.law]; simp)

end Execution

#print axioms within_allocation
#print axioms cells
#print axioms address_cap
#print axioms priced_bound
#print axioms Execution.fetch
#print axioms Execution.prices
#print axioms Execution.local_bounds
#print axioms Execution.space_at
#print axioms Execution.peak_at
#print axioms Execution.peak_bound

end CVPRelease.BasisGrid
