import ExactCVP.ReleaseInvoke
import ExactCVP.ReleaseInstallCost

/-!
# Physical installation of a guest input

`install` runs the fixed 15-instruction program `code` at the caller's PC.
The return address is exactly the first PC after the fragment. The journal
contains absolute physical destinations in the order of the header and tags.
The only inputs in the temporary register bank are F in 220 and p in 228.
-/

namespace CVPRelease.Install

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open CVPRelease.Guest

/-- The fall-through address, immediately before any continuation executes. -/
def ret (pc : ℕ) : ℕ := pc + (code pc).length

@[simp] theorem ret_eq (pc : ℕ) : ret pc = pc+15 := rfl

variable {H : Program} {s t : State} {F p : ℕ} {x : List Bool}

/-- The charged deterministic run and its ABI effects. `trace` records the
exact times of all high writes, including the zero-valued empty header. -/
structure Execution (H : Program) (F p : ℕ) (s t : State) (x : List Bool) : Prop where
  run_eq : run H (ticks (x.length+1)) s = PMF.pure t
  entry : Invoke.Entry F (ret s.pc) t x (List.range (x.length+1))
  frame : Frame F s.mem t.mem
  input : Source p x t.mem
  unchanged : ∀ i ≤ x.length, t.mem (p+i) = s.mem (p+i)
  ptr : t.mem 228 = (p : ℤ)
  outside : SameOutside (area F (x.length+1)) s.mem t.mem
  writes : WritePrefix H s (ticks (x.length+1)) (area F (x.length+1))
  trace : Trace H s F (x.length+1)
  count : ticks (x.length+1) ≤ 15*(x.length+1)
  time_eq : t.time = s.time + charge F p s.pc x (x.length+1)
  total : t.time + logBits F (List.range (x.length+1)) ≤
    s.time + 308*(x.length+1)*(1 + addressBits F + addressBits s.pc)
  log : logBits F (List.range (x.length+1)) ≤ 2*(x.length+1)*(1 + addressBits F)
  peak : t.peak ≤ s.peak + 2*(t.time-s.time)

theorem Start.execute (h : Start H F p s x) (wf : WellFormed s) :
    ∃ t : State, Execution H F p s t x := by
  obtain ⟨t, c⟩ := h.checkpoint (i := x.length+1) le_rfl
  have fit := h.fits
  refine ⟨t, c.path, c.entry wf, frame_of_outside c.outside, c.front.source, ?_, c.front.ptr,
    c.outside, c.writes, h.trace, ticks_bound _, c.time, ?_, logBits_range (by omega),
    peak_le_initial_plus_twice_elapsed H _ s t wf c.member⟩
  · exact fun i hi => (c.front.source.read i hi).trans (h.source.read i hi).symm
  · rw [c.time, Nat.add_assoc]
    exact Nat.add_le_add_left (total_bound h.toLayout s.pc) _

/-- Main interface. The source may end immediately before F. There are no
initialization or width requirements on other scratch cells, and the
ambient program can have arbitrary code on both sides of the placement. -/
theorem install (placed : Placed H s.pc (code s.pc)) (live : s.halted = false)
    (wf : WellFormed s) (base : s.mem 220 = (F : ℤ)) (ptr : s.mem 228 = (p : ℤ))
    (high : 257 ≤ F) (low : 257 ≤ p) (fits : p+1+x.length ≤ F)
    (header : s.mem p = (x.length : ℤ)) (tags : Pilot.B.Tagged s.mem (p+1) x)
    (clean : Clean F s.mem) :
    ∃ t : State, Execution H F p s t x :=
  Start.execute ⟨⟨high, low, fits, base, ptr, header, tags⟩, placed, live, clean⟩ wf

namespace Execution

variable (e : Execution H F p s t x)
include e

theorem time : t.time ≤ s.time + 308*(x.length+1)*(1 + addressBits F + addressBits s.pc) :=
  (Nat.le_add_right _ _).trans e.total

theorem live : t.halted = false := e.entry.live

theorem pc : t.pc = s.pc + 15 := e.entry.pc

theorem regs : Regs F (x.length+1) t.mem := by
  simpa only [List.length_range] using e.entry.regs

/-- The two physical cells of each installed word agree with the original
input and contain its absolute destination in the adjacent log slot. -/
theorem pair (i : ℕ) (hi : i ≤ x.length) :
    t.mem (data F i) = loadBits x i ∧ t.mem (slot F i) = (data F i : ℤ) := by
  refine ⟨e.entry.image.values i, ?_⟩
  rw [e.entry.image.journal, List.getElem?_eq_getElem (by simp; omega)]
  simp

/-- Every physical cell of the installed interval is written exactly once,
including cells that were and remain zero. -/
theorem unique_write (a : ℕ) (lo : F ≤ a) (hi : a < F+2*(x.length+1)) :
    ∃! k, k < ticks (x.length+1) ∧ Hit H s k a := by
  let j := (a-F)/2
  have hj : j < x.length+1 := by unfold j; omega
  have once (l k : ℕ) (hl : l < ticks (x.length+1)) (hk : k < ticks (x.length+1))
      (left : Hit H s l a) (right : Hit H s k a) : l = k := by
    obtain ⟨i, _, li⟩ := (e.trace l hl a lo).mp left
    obtain ⟨r, _, kr⟩ := (e.trace k hk a lo).mp right
    unfold ticks data slot at li kr
    omega
  have existsHit : ∃ k < ticks (x.length+1), Hit H s k a := by
    rcases partition F a lo with h | h
    · have hk : ticks j + 5 < ticks (x.length+1) := by unfold ticks; omega
      exact ⟨_, hk, (e.trace _ hk a lo).mpr ⟨j, hj, Or.inl ⟨rfl, h⟩⟩⟩
    · have hk : ticks j + 9 < ticks (x.length+1) := by unfold ticks; omega
      exact ⟨_, hk, (e.trace _ hk a lo).mpr ⟨j, hj, Or.inr ⟨rfl, h⟩⟩⟩
  obtain ⟨k, hk, hit⟩ := existsHit
  exact ⟨k, ⟨hk, hit⟩, fun l hl => once l k hl.1 hk hl.2 hit⟩

/-- Both the caller frame and the tighter write exclusion hold throughout. -/
theorem prefix_frame (k : ℕ) (hk : k ≤ ticks (x.length+1)) (u : State)
    (hu : u ∈ (run H k s).support) :
    SameOutside (area F (x.length+1)) s.mem u.mem ∧ Frame F s.mem u.mem := by
  have fr := e.writes.frame k hk u hu
  exact ⟨fr, frame_of_outside fr⟩

/-- Additional fuel runs the caller's actual continuation, starting live. -/
theorem continue_run (fuel : ℕ) :
    run H (ticks (x.length+1) + fuel) s = run H fuel t := by
  rw [run_add, e.run_eq, PMF.pure_bind]

end Execution

end CVPRelease.Install
