import ExactCVP.ReleaseCanonRowsPlaced

/-! # Local prices, sparse space and the live DenomRAM breakpoint -/

namespace CVPRelease.CanonRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagLayout (Bases Layout Header)
open GramCore (Data Column)
open Spec (Basis cvpBits)
open CVP.Parameters (Schedule)
open Edge (ExactRun)
open scoped RSA.Machine.Primitives

variable {a : Bases} {c : Schedule} {L m n w g f p d k : ℕ} {D : ℤ}
    {X : Data m n} {y : Column m} {A B : Basis m n} {t : Fin m → ℚ}
    {s u v z : Memory} {W : Window}

open LinftySVP.Algorithm (space run_add run_one)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)

variable {P : Program} {x q y' : State} {i : ℕ}

open LinftySVP.Algorithm (Instr)

def spacePoly (m n w F P : ℕ) :=
  (257 + extra m n) * (addrPoly m n F P + timePoly m n w F P + 1)

theorem cells (f m n : ℕ) : (writes f m n).card ≤ 257 + extra m n := by
  have sub : writes f m n ⊆ Finset.range 257 ∪ rg f (extra m n) := by
    intro i hi
    rw [mem_writes] at hi
    rw [Finset.mem_union, Finset.mem_range, mem_rg, ← next_eq, nextFree]
    omega
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (by simp [rg]))

theorem priced_bound {op : Instr} {hi b pc : ℕ}
    (fit : LinftySVP.WordRAM.Compiler.InstructionBounds hi b s op)
    (mem : op ∈ program pc) : ∀ i ∈ pricedAddresses s op, i ≤ max hi (pc+76) := by
  have limit (i : ℕ) (access : i ∈ memoryAddresses s op) : i ≤ max hi (pc+76) :=
    (BatchSetup.memory_bound fit i access).le.trans (le_max_left ..)
  cases op <;> try exact limit
  case jmpPos d target =>
    have dest : target ≤ pc+76 := (BatchSetup.jump_range _ _ _ _ mem).2
    simp only [pricedAddresses, List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl)
    · exact limit i (by simp [memoryAddresses])
    · exact dest.trans (le_max_right ..)

theorem sites {pc : ℕ} (here : At P pc (program pc)) :
    At P pc (GramRAM.code copyText pc) ∧
    At P (pc+30) (GramRAM.code setupText (pc+30)) ∧
    At P (pc+38) (DenomRAM.code (pc+38)) ∧
    At P (pc+68) (GramRAM.code finishText (pc+68)) := by
  change At P pc (fragment ctl (lowered (.seq copyText
    (.seq setupText (.seq DenomRAM.denomText finishText)))) pc) at here
  exact ⟨here.first, here.second.first, here.second.second.first, here.second.second.second⟩

namespace Execution
variable (h : Execution P x y' f w A t)
include h

theorem prices : AtSteps P (ticks m n) x
    (FitsPrice (addrPoly m n f.size x.pc.size) (timePoly m n w f.size x.pc.size)) := by
  intro j hj v hv alive op fetch
  obtain ⟨lo,hi⟩ := h.inside hj hv
  have site := h.site (v.pc-x.pc) (by rw [length]; omega)
  rw [Nat.add_sub_of_le lo, fetch] at site
  have cap := priced_bound (h.bounds j hj v hv alive op fetch)
    (show op ∈ program x.pc from List.mem_of_getElem? site.symm)
  exact ⟨fun d hd => Nat.size_le.mp ((Nat.size_le_size (cap d hd)).trans (addr_bound ..)),
    KernelRAM.operands_bound h.law h.live h.polynomial hj hv fetch⟩

theorem space_at (hi : i ≤ ticks m n) (hq : q ∈ (run P i x).support) :
    space q.mem ≤ space x.mem + spacePoly m n w f.size x.pc.size := by
  have words := (h.prefix_at hi hq).2.2.2
  have fr := h.physical.frame_at hi hq
  have cap (a : ℕ) (hit : a ∈ writes f m n) : a ≤ nextFree f m n+n := by
    rw [mem_writes, zeros_eq] at hit
    have := h.high
    have := score_eq f m n
    rw [nextFree, zeros_eq]
    omega
  have addr : addressBits (nextFree f m n+n) ≤ addrPoly m n f.size x.pc.size :=
    (Nat.size_le_size (le_max_left _ (x.pc+76))).trans (addr_bound ..)
  have count := cells f m n
  apply (DenomRAM.space_frame fr cap words).trans
  unfold spacePoly
  gcongr

theorem peak_at (hi : i ≤ ticks m n) (hq : q ∈ (run P i x).support) :
    q.peak ≤ max x.peak (space x.mem + spacePoly m n w f.size x.pc.size) := by
  induction i generalizing q with
  | zero =>
    obtain rfl : q = x := (PMF.mem_support_pure_iff _ _).mp hq
    exact le_max_left ..
  | succ i ih =>
    have liveSpace := h.space_at hi hq
    rw [run_add] at hq
    obtain ⟨u,hu,step⟩ := (PMF.mem_support_bind_iff ..).mp hq
    rw [run_one] at step
    exact (DenomRAM.step_peak step).trans
      (max_le (ih (Nat.le_of_succ_le hi) hu) (liveSpace.trans (le_max_right ..)))

theorem peak : y'.peak ≤ max x.peak (space x.mem + spacePoly m n w f.size x.pc.size) :=
  h.peak_at le_rfl (by rw [h.law]; simp)

/-- The data produced by the copy is the data used at offset 38.
The public kernel's return is the input to the eight final transfers. -/
theorem calls :
    ∃ b r j : State, Trace f w A t x.mem b.mem r.mem j.mem y'.mem ∧
      run P (copyTicks m n) x = PMF.pure b ∧ b.pc = x.pc+30 ∧ b.halted = false ∧
      run P 8 b = PMF.pure r ∧ r.pc = x.pc+38 ∧ r.halted = false ∧
      At P r.pc (DenomRAM.code r.pc) ∧
      run P (DenomRAM.ticks (m*n+m)) r = PMF.pure j ∧ j.pc = x.pc+68 ∧ j.halted = false ∧
      DenomRAM.Billed P r j (DenomRAM.ticks (m*n+m)) ∧
      DenomRAM.Prepared A t (score f m n) j.mem ∧ run P 8 j = PMF.pure y' := by
  obtain ⟨b,r,j,tr⟩ := h.trace
  obtain ⟨copyAt,setupAt,callAt,_⟩ := sites h.site
  obtain ⟨u,mb,copy⟩ := BatchSetup.passage tr.copy.steps h.alive
  subst b
  have pc₁ : u.pc = x.pc+30 := copy.pc
  rw [← pc₁] at setupAt
  obtain ⟨v,mr,setup⟩ := BatchSetup.passage tr.setup.steps copy.live
  subst r
  have pc₂ : v.pc = x.pc+38 := by rw [setup.pc, pc₁]; rfl
  rw [← pc₂] at callAt
  obtain ⟨q,mj,call⟩ := BatchSetup.passage tr.call.steps setup.live
  subst j
  have pc₃ : q.pc = x.pc+68 := by rw [call.pc, pc₂]; rfl
  have one := copy.law P copyAt
  have two := setup.law P setupAt
  have three := call.law P callAt
  have law := h.law
  rw [ticks, run_add, one, PMF.pure_bind, run_add, two, PMF.pure_bind, run_add, three,
    PMF.pure_bind] at law
  exact ⟨u,v,q,tr,one,pc₁,copy.live,two,pc₂,setup.live,callAt,three,pc₃,call.live,
    QueryRAM.billed tr.call DenomRAM.clean setup.live callAt three call.live,
    tr.written.prepared,law⟩

end Execution

#print axioms Execution.prices
#print axioms Execution.space_at
#print axioms Execution.peak
#print axioms Execution.calls

end CVPRelease.CanonRows
