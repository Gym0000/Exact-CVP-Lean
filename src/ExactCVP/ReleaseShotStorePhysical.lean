import ExactCVP.ReleaseShotStoreLoop

/-!
# Relocation, prefix bounds, and real machine charges

The word allowance w counts magnitude bits of accepted cells. Taking
w = width B works for a magnitude cap B. The counter l can exceed F.
The code endpoint, including the absolute exit target, is pc + 18.
-/

namespace CVPRelease.ShotStore

open LinftySVP.Algorithm (Memory Program State WellFormed addressBits bits run run_add
  run_support_extend peak_le_initial_plus_twice_elapsed)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (PrefixIn WordsAt)
open RSA.RAM.Lib.Compose (Runs)
open SVPBoost (Reply)
open ShortBits (width)
open CVPRelease.Flow (Segment Exit)

/-- Deterministic movement of a live caller with the same host, a specified
continuation PC, exact ticks and an upper bound on the elapsed charge. -/
structure Adaptive.Move (P : Program) (s t : State) (pc k cost : ℕ) : Prop where
  start : s.halted = false
  law : run P k s = PMF.pure t
  next : t.pc = pc
  live : t.halted = false
  time : t.time ≤ s.time + cost

namespace Adaptive.Move

variable {P : Program} {s t u : State} {pc pc' k k' cost cost' : ℕ}
  (h : Adaptive.Move P s t pc k cost)
include h

theorem resume (j : ℕ) : run P (k+j) s = run P j t := Input.continue_run h.law j

theorem reachable : t ∈ (run P k s).support := by rw [h.law]; simp

theorem well (wf : WellFormed s) : WellFormed t := Input.run_wellFormed wf h.reachable

theorem peak (wf : WellFormed s) : t.peak ≤ s.peak + 2 * cost := by
  have := peak_le_initial_plus_twice_elapsed P k s t wf h.reachable
  have := h.time
  omega

theorem trans (g : Adaptive.Move P t u pc' k' cost') :
    Adaptive.Move P s u pc' (k+k') (cost+cost') :=
  ⟨h.start, (h.resume k').trans g.law, g.next, g.live,
    by have := h.time; have := g.time; omega⟩

theorem segment {α : Type} (v : α) : Segment P s k (PMF.pure (Exit.mk v t k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hx
    exact le_rfl
  · intro x hx
    obtain rfl := (PMF.mem_support_pure_iff ..).mp hx
    exact h.reachable
  · intro N hN
    rw [PMF.pure_bind]
    exact (congrArg (fun j => run P j s) (Nat.add_sub_of_le hN).symm).trans (h.resume _)

end Adaptive.Move

def window (F l w : ℕ) : Window := ⟨258, F, width l + w, by decide⟩

def wordBound (F pc l w : ℕ) : ℕ := width l + w + width (max F (pc+18)) + 2

def price (F pc l w n : ℕ) : ℕ :=
  (1 + 3 * width (max F (pc+18)) + (wordBound F pc l w + 1) * (wordBound F pc l w + 1)) * ticks n

theorem wordBound_eq (F pc l w : ℕ) :
    wordBound F pc l w = ((window F l w).env (pc+18)).width := by
  simp only [wordBound, window, Window.env, ShortBits.width_eq]
  rfl

theorem price_eq (F pc l w n : ℕ) :
    price F pc l w n = (window F l w).unit (pc+18) * ticks n := by
  rw [price, wordBound_eq, ShortBits.width_eq, Window.unit, LinftySVP.Layered.price, sq]
  rfl

/-- An explicit polynomial in the independent widths, linear in row length. -/
theorem price_bound (F pc l w n : ℕ) :
    price F pc l w n ≤
      (1 + 3 * (width F + width pc + 6) + (width l + w + width F + width pc + 9)^2) *
        (9 * (n+1)) := by
  have addr : width (max F (pc+18)) ≤ width F + width pc + 6 := by
    simp only [ShortBits.width_eq]
    have add : (pc+18).size ≤ pc.size + 5 + 1 := Clear.bits_add_le pc 18
    rcases le_total F (pc+18) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  unfold price wordBound
  apply Nat.mul_le_mul _ (by rw [ticks_eq]; omega)
  rw [sq]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))

variable {P : Program} {s t v : State} {m : Memory} {F d dest n l w B k : ℕ} {r : Reply n}

theorem Fits.of_magnitude (cap : ∀ z, r = some z → ∀ i, (z i).natAbs ≤ B) :
    Fits (width B) r := by
  cases r with
  | none => exact fits_none n (width B)
  | some z =>
    rw [ShortBits.width_eq]
    exact fun i => Nat.size_le_size (cap z rfl i)

theorem window_fits (F l : ℕ) (h : Fits w r) :
    addressBits l ≤ ((window F l w).env 0).width ∧ Fits ((window F l w).env 0).width r := by
  have small : l.size + w ≤ ((window F l w).env 0).width := by
    simp only [window, Window.env, ShortBits.width_eq]
    omega
  exact ⟨(Nat.le_add_right ..).trans small, fun i =>
    (h i).trans ((Nat.le_add_left ..).trans small)⟩

/-- The exact path and the span share their two endpoint memories. -/
structure Returned (P : Program) (F d dest l w : ℕ) (r : Reply n) (s t : State) : Prop where
  layout : Layout F d dest n
  entry : Entry d dest l r s.mem
  fits : Fits w r
  placed : At P s.pc (code s.pc)
  path : ScoreRAM.Traced (window F l w) text s.mem t.mem (ticks n)
    (writes dest n) (accessLog d dest r)
  result : Stored d dest l r t.mem
  span : Span (window F l w) (s.pc+18) P s t (ticks n)
  move : Adaptive.Move P s t (s.pc+18) (ticks n) (price F s.pc l w n)

/-- No upper bound on the PC or initialization of scratch or output is required. -/
theorem placed_run (lay : Layout F d dest n) (h : Entry d dest l r s.mem) (fit : Fits w r)
    (live : s.halted = false) (pl : At P s.pc (code s.pc)) :
    ∃ t, Returned P F d dest l w r s t := by
  obtain ⟨wl, wide⟩ := window_fits F l fit
  obtain ⟨a, tr, result⟩ := exact_run (W := window F l w) lay h wl wide
  obtain ⟨t, mem, pc, running, spans⟩ := tr.steps s rfl
  have span := spans P live pl (s.pc+18) le_rfl
  exact ⟨t, lay, h, fit, pl, mem.symm ▸ tr, mem.symm ▸ result, span, live, span.run,
    pc, running live, by rw [price_eq]; exact span.time⟩

namespace Returned

variable (h : Returned P F d dest l w r s t)
include h

theorem runs : Runs (window F l w) text s.mem (ticks n) (writes dest n)
    (fun m => Stored d dest l r m ∧ SameOutside (writes dest n) s.mem m) :=
  h.path.runs ⟨h.result, h.path.frame⟩

theorem pre : PrefixIn text s.mem (ticks n) (writes dest n) := h.path.writes

theorem writePrefix : WritePrefix P s (ticks n) (writes dest n) :=
  h.pre P s rfl h.move.start h.placed

theorem frame : SameOutside (writes dest n) s.mem t.mem := h.path.frame

theorem bounds : PrefixBounds P s (ticks n) F (wordBound F s.pc l w) := by
  rw [wordBound_eq]
  exact h.span.prefix

theorem table : WordsAt t.mem dest (List.ofFn (r.getD 0)) := Edge.rowAt_iff_words.mp h.result.row

theorem previous (a : ℕ) (ha : 258 ≤ a) (lo : a < dest) : t.mem a = s.mem a :=
  h.frame a (by rw [mem_writes]; omega)

theorem prior_rows {base rows : ℕ} (high : 258 ≤ base) (before : base+rows*n ≤ dest)
    (j : Fin rows) (i : Fin n) :
    t.mem (base+j.val*n+i.val) = s.mem (base+j.val*n+i.val) := by
  have := Edge.row_end j n
  apply h.previous <;> omega

theorem prefix_state (le : k ≤ ticks n) (hv : v ∈ (run P k s).support) :
    v.halted = false ∧ v.time ≤ t.time ∧ v.peak ≤ t.peak ∧
    SameOutside (writes dest n) s.mem v.mem := by
  obtain ⟨u, hu, rest⟩ := run_support_extend _ _ _ le hv
  rw [h.move.law, PMF.mem_support_pure_iff] at hu
  subst u
  obtain ⟨time, peak⟩ := FasterSVP.RAM.run_mono _ _ _ _ rest
  exact ⟨Export.live_before rest h.move.live, time, peak, h.writePrefix.frame _ le v hv⟩

theorem prefix_clean (clean : Guest.Clean F s.mem) (le : k ≤ ticks n)
    (hv : v ∈ (run P k s).support) : Guest.Clean F v.mem := by
  have := h.layout.high
  have := h.layout.sep
  have := h.layout.room
  exact fun a ha => (h.writePrefix.frame _ le v hv a (by rw [mem_writes]; omega)).trans (clean a ha)

end Returned

end CVPRelease.ShotStore
