import ExactCVP.ReleaseTagsStores
import ExactCVP.ReleaseTagsTrace

/-!
# The boundary between the external call and the tag gate

The vector call deliberately omits register 217 from its caller frame.
The installed capacity is still available from the more precise frame
after setup. We retain this fact on the same physical execution.
-/

namespace CVPRelease.Tags

open Guest CVPRelease.Flow Simulation
open LinftySVP.Algorithm (Program Memory State run run_add execute space addressBits WellFormed
  peak_le_initial_plus_twice_elapsed init init_wellFormed loadBits)
open scoped ENNReal

variable {H G : Program} {s t : State} {F p out pc cap T : ℕ} {x : List Bool}
  {total correct : Memory → Prop} {μ : PMF (Exit Mark)} {y : Exit Mark}

def gatePC (pc size : ℕ) := pc + (48+16*size)

def callCode (pc : ℕ) (G : Program) : Program :=
  VectorCall.code pc G ++ code (gatePC pc G.length)

theorem call_length (pc : ℕ) (G : Program) : (callCode pc G).length = 70+16*G.length := by
  rw [callCode, List.length_append, VectorCall.size, code_length]
  omega

theorem placed_call (pre G post : Program) :
    Placed (pre ++ callCode pre.length G ++ post) pre.length (callCode pre.length G) := by
  intro i hi
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem parts (pl : Placed H pc (callCode pc G)) :
    Placed H pc (VectorCall.code pc G) ∧
    Placed H (gatePC pc G.length) (code (gatePC pc G.length)) := by
  unfold callCode at pl
  have tail := Address.placed_right pl
  rw [VectorCall.size] at tail
  exact ⟨Address.placed_left pl, tail⟩

/-- Retain the actual value of the installed capacity at the joint return
of the randomized call. This proof uses the original vector program. -/
theorem vector_with_capacity (pl : Placed H s.pc (VectorCall.code s.pc G))
    (st : VectorCall.Start F p out s x) (sol : Spec.Trial G x T total correct) :
    ∃ μ, VectorCall.Run H G F p out s x T μ ∧
      ∀ y ∈ μ.support, y.state.mem 217 = (ShortBits.cap x.length : ℤ) := by
  unfold VectorCall.code at pl
  obtain ⟨u, setup, entry, mem, clock, su⟩ := VectorCall.setup_run (Address.placed_left pl) st
  have mid : Placed H u.pc (Install.code u.pc ++ Export.linkedCode (u.pc+15) G) := by
    rw [entry, show s.pc+2+15 = s.pc+17 by omega]
    exact Address.placed_right pl
  obtain ⟨v, install⟩ := Install.install (Address.placed_left mid) su.live su.well su.bank su.ptr
    su.high su.low su.fits su.header su.tags su.clean
  have low := st.low
  have high := st.high
  have sep := st.above
  have dst : v.mem 216 = (out : ℤ) := (install.frame 216 (by omega) (by decide)).trans su.dest
  have limit : v.mem 217 = (ShortBits.cap x.length : ℤ) := by
    rw [install.frame 217 (by omega) (by decide), mem, Finsupp.update_apply, ite_eq_left rfl]
  obtain ⟨ν, cert, _⟩ := Export.linked_trial (base := u.pc+15) (Address.placed_right mid)
    install.entry sol dst limit (by omega) st.room
  let k := 2 + Install.ticks (x.length+1)
  have prologue : run H k s = PMF.pure v := by
    rw [show k = 2 + Install.ticks (x.length+1) from rfl, run_add, setup, PMF.pure_bind,
      install.run_eq]
  have span := cert.physical.prepend prologue
  have capSaved (y : Exit Mark) (hy : y ∈ ν.support) :
      y.state.mem 217 = (ShortBits.cap x.length : ℤ) :=
    ((cert.returned y hy).frame 217 (by omega) (by decide) (by omega)).trans limit
  refine ⟨ν.map (Exit.after k), ⟨span, ?_, ?_, ?_⟩, ?_⟩
  · rw [PMF.map_comp]
    exact cert.exactLaw
  · intro y hy
    have phys := span.physical y hy
    have well := Export.well_after st.well phys
    have peak := peak_le_initial_plus_twice_elapsed H _ s _ st.well phys
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    have ret := cert.returned z hz
    have frame (i : ℕ) (hi : i < F) (hne : i ≠ 217) (own : i < 220 ∨ 240 ≤ i)
        (away : i < out ∨ out + ShortBits.cap x.length < i) : z.state.mem i = s.mem i := by
      rw [ret.frame i hi own away, install.frame i hi own, mem, Finsupp.update_apply,
        ite_eq_right hne]
    have elapsed : z.state.time ≤ s.time + VectorCall.price F p s.pc G.length x.length T := by
      have first := install.time
      rw [clock, entry] at first
      have last := ret.time
      rw [entry, show s.pc+2+15 = s.pc+17 by omega] at last
      unfold VectorCall.price
      omega
    refine ⟨ret.live, ?_, well, ret.result, ret.regs, ret.clean, frame, ?_, elapsed, ?_⟩
    · change z.state.pc = _
      rw [ret.stop, Export.linked_length, entry]
      omega
    · intro i hi
      have := st.fits
      exact frame _ (by omega) (by omega) (by omega) (by omega)
    · simp only [Exit.after] at peak ⊢
      omega
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact (cert.returned z hz).copied
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact capSaved z hz

/-- The guest contributes its own sparse space once, bounded by the
stand-alone trial's peak even on a failed outcome. -/
theorem trial_space (r : VectorCall.Run H G F p out s x T μ)
    (sol : Spec.Trial G x T total correct) (hy : y ∈ μ.support) : space y.value.guest.mem ≤ T := by
  have member : result y ∈ (execute G x (T+1)).support := by
    rw [← r.exactLaw]
    exact (PMF.mem_support_map_iff ..).mpr ⟨y, hy, rfl⟩
  have well : WellFormed y.value.guest :=
    Export.well_after (P := G) (k := T+1) (init_wellFormed (loadBits x)) member
  exact le_trans well (sol.1 _ member).2.2.1

/-- The gate starts at the common return PC, with the installed capacity
and original destination, regardless of the exported status and tags. -/
theorem after_vector (st : VectorCall.Start F p out s x) (r : VectorCall.Run H G F p out s x T μ)
    (pl : Placed H (gatePC s.pc G.length) (code (gatePC s.pc G.length)))
    (hy : y ∈ μ.support) (limit : y.state.mem 217 = (ShortBits.cap x.length : ℤ)) :
    ∃ t, Returned H F out (gatePC s.pc G.length) (ShortBits.cap x.length)
      y.value.journal.length y.value.guest.mem y.state t := by
  have ret := r.valid y hy
  have high := st.high
  have low := st.low
  have sep := st.above
  have dst := (ret.frame 216 (by omega) (by decide) (by decide) (by omega)).trans st.dest
  exact run_tags ret.live ret.next pl ret.regs.1 dst limit (by omega) st.room ret.result ret.clean

#print axioms callCode
#print axioms vector_with_capacity
#print axioms after_vector

end CVPRelease.Tags
