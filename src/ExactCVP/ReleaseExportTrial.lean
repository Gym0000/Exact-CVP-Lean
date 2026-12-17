import ExactCVP.ReleaseExportSegment

/-!
# A coupled trial with a physical output and a released guest bank

The proof witnesses a distribution on the live return states of the same
host program. The guest state in each mark is only a mathematical witness.
-/

namespace CVPRelease.Export
open LinftySVP.Algorithm Guest Simulation CVPRelease.Flow
open scoped ENNReal

variable {P G : Program} {s : State} {F out base cap T : ℕ}
  {xs : List ℕ} {x : List Bool} {total correct : Memory → Prop}
  {μ ν : PMF (Exit Mark)} {y : Exit Mark}

def linkedFuel (cap T : ℕ) (xs : List ℕ) : ℕ :=
  stride*(T+1) + suffixFuel cap (xs.length+(T+1))

/-- Both the physical suffix and the invocation run in P. -/
theorem suffix_after_trial (h : Invoke.Contract P G F base s x xs T total μ)
    (pl : Placed P (boundary base G.length) (fullCode (boundary base G.length)))
    (dst : s.mem 216 = (out : ℤ)) (limit : s.mem 217 = (cap : ℤ))
    (low : 257 ≤ out) (room : out+1+cap ≤ F) (hy : y ∈ μ.support) :
    ∃ t, Released P F out (boundary base G.length) cap y.value.guest.mem y.value.journal
      y.state t := by
  obtain ⟨pc, live, _, _, _, _, regs, im, frame, _, _, _⟩ := h.returned y hy
  exact run_export_clear live pc pl regs im
    ((frame 216 (by omega) (by decide)).trans dst)
    ((frame 217 (by omega) (by decide)).trans limit) low room

/-- Uniform bounds for all outcomes, including garbage on unsuccessful ones. -/
structure Delivered (P G : Program) (F out base cap : ℕ) (s : State) (xs : List ℕ)
    (T : ℕ) (total : Memory → Prop) (z : Exit Mark) : Prop where
  live : z.state.halted = false
  stop : z.state.pc = base + (linkedCode base G).length
  guest : total z.value.guest.mem
  result : Result out cap z.value.journal.length z.value.guest.mem z.state.mem
  copied : ∀ reply, Spec.Stores z.value.guest.mem reply → reply.length ≤ cap →
    z.state.mem 224 = 1 ∧ Spec.Stores (view out z.state.mem) reply
  clean : Clean F z.state.mem
  regs : Guest.Regs F 0 z.state.mem
  frame : OutputFrame F out cap s.mem z.state.mem
  time : z.state.time ≤ s.time + linkedBudget F base G.length cap T xs
  peak : z.state.peak ≤ s.peak + 2 * linkedBudget F base G.length cap T xs
  suffix : ∃ v, Released P F out (boundary base G.length) cap z.value.guest.mem
    z.value.journal v z.state

structure Contract (P G : Program) (F out base cap : ℕ) (s : State) (x : List Bool)
    (xs : List ℕ) (T : ℕ) (total : Memory → Prop) (ν : PMF (Exit Mark)) : Prop where
  physical : Segment P s (linkedFuel cap T xs) ν
  exactLaw : ν.map result = execute G x (T+1)
  returned : ∀ z ∈ ν.support, Delivered P G F out base cap s xs T total z

/-- The continuation takes the actual number of ticks consumed by each
outcome. Choosing witnesses here only packages the already proved pure runs. -/
theorem finish_trial (h : Invoke.Contract P G F base s x xs T total μ)
    (pl : Placed P (boundary base G.length) (fullCode (boundary base G.length)))
    (entry : Invoke.Entry F base s x xs)
    (dst : s.mem 216 = (out : ℤ)) (limit : s.mem 217 = (cap : ℤ))
    (low : 257 ≤ out) (room : out+1+cap ≤ F) :
    ∃ ν, Contract P G F out base cap s x xs T total ν := by
  classical
  have all (y : Exit Mark) : ∃ t, y ∈ μ.support →
      Released P F out (boundary base G.length) cap y.value.guest.mem y.value.journal
        y.state t := by
    by_cases hy : y ∈ μ.support
    · obtain ⟨t, r⟩ := suffix_after_trial h pl dst limit low room hy
      exact ⟨t, fun _ => r⟩
    · exact ⟨y.state, fun mem => (hy mem).elim⟩
  choose finish spec using all
  let ticks := fun y : Exit Mark => fullSteps cap y.value.journal.length (y.value.guest.mem 0)
  let deliver := fun y : Exit Mark => Exit.mk y.value (finish y) (y.ticks + ticks y)
  have phys : Segment P s (linkedFuel cap T xs) (μ.map deliver) := by
    apply continue_segment h.physical finish ticks
    intro y hy
    obtain ⟨_, _, _, _, _, _, _, _, _, le, _⟩ := h.returned y hy
    exact ⟨(spec y hy).path.run_eq, fullSteps_le cap le _⟩
  refine ⟨μ.map deliver, phys, ?_, ?_⟩
  · rw [PMF.map_comp]
    exact h.exactLaw
  · intro z hz
    have member := phys.physical z hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    have r := spec y hy
    obtain ⟨_, _, _, _, _, good, _, _, frame, _⟩ := h.returned y hy
    have clock := linked_time h hy entry.high r
    have peak := peak_le_initial_plus_twice_elapsed P _ s _ entry.well member
    change (finish y).peak ≤ s.peak + 2 * ((finish y).time - s.time) at peak
    refine ⟨r.path.live, ?_, good, r.result, fun _ => r.stores, r.clean, r.regs, ?_,
      clock, ?_, y.state, r⟩
    · change (finish y).pc = _
      rw [r.stop, fullCode_length, linked_length, boundary, stride, Nat.add_assoc]
    · intro a ha own away
      exact (r.frame a ha own away).trans (frame a ha own)
    · change (finish y).peak ≤ _
      omega

/-- The distribution at the physical continuation has exactly the guest's
standalone law on marks, regardless of which lengths pass the checks. -/
theorem linked_trial (pl : Placed P base (linkedCode base G))
    (entry : Invoke.Entry F base s x xs) (sol : Spec.Trial G x T total correct)
    (dst : s.mem 216 = (out : ℤ)) (limit : s.mem 217 = (cap : ℤ))
    (low : 257 ≤ out) (room : out+1+cap ≤ F) :
    ∃ ν, Contract P G F out base cap s x xs T total ν ∧
      (2 : ℝ≥0∞)/3 ≤ ν.toOuterMeasure {z | correct z.value.guest.mem} := by
  obtain ⟨compiler, suffix⟩ := linked_parts pl
  obtain ⟨μ, h, _⟩ := Link.trial compiler entry sol
  obtain ⟨ν, cert⟩ := finish_trial h suffix entry dst limit low room
  refine ⟨ν, cert, ?_⟩
  have success := sol.2
  rw [← cert.exactLaw, PMF.toOuterMeasure_map_apply] at success
  exact success

/-- If successful answers fit, the success event concerns only the live
physical output, including the status word, after complete erasure. -/
theorem linked_replies {good : List Bool → Prop} (pl : Placed P base (linkedCode base G))
    (entry : Invoke.Entry F base s x xs) (sol : Spec.Trial G x T total correct)
    (answers : ∀ g, correct g → ∃ reply, Spec.Stores g reply ∧ reply.length ≤ cap ∧ good reply)
    (dst : s.mem 216 = (out : ℤ)) (limit : s.mem 217 = (cap : ℤ))
    (low : 257 ≤ out) (room : out+1+cap ≤ F) :
    ∃ ν, Contract P G F out base cap s x xs T total ν ∧
      (2 : ℝ≥0∞)/3 ≤ ν.toOuterMeasure
        {z | z.state.mem 224 = 1 ∧ ∃ reply, Spec.Stores (view out z.state.mem) reply ∧ good reply} := by
  obtain ⟨ν, cert, success⟩ := linked_trial pl entry sol dst limit low room
  refine ⟨ν, cert, success.trans (ν.toOuterMeasure_mono ?_)⟩
  rintro z ⟨ok, hz⟩
  obtain ⟨reply, stored, fits, valid⟩ := answers _ ok
  obtain ⟨status, answer⟩ := (cert.returned z hz).copied reply stored fits
  exact ⟨status, reply, answer, valid⟩

end CVPRelease.Export
