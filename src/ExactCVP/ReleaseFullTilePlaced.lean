import ExactCVP.ReleaseFullTilePrice

/-! # The deterministic returning path in an arbitrary caller -/
namespace CVPRelease.FullTile

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable RowAt)
open Split (IntTable)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
variable {H : Program} {s t : State} {a b c d T w : ℕ} {l : Locations}
  {J : Split.IntInput a b c d} {g : Split.BlockId a b c T}


/-- At any absolute PC the first real instruction writes zero. -/
theorem first (here : Guest.Placed H s.pc (code s.pc)) :
    H[s.pc]? = some (.const 20 0) :=
  here 0 (by rw [code_length]; decide)

/-- Positive execution establishes the space invariant. The incoming peak
need not already dominate the space of the caller's dirty memory. -/
theorem after_first {j : ℕ} (here : Guest.Placed H s.pc (code s.pc))
    (live : s.halted = false) (hj : 0 < j) (seen : t ∈ (run H j s).support) :
    WellFormed t ∧ t.peak ≤ max s.peak (space s.mem) + 2*(t.time-s.time) := by
  cases j with
  | zero => contradiction
  | succ j =>
    rw [Nat.add_comm j 1,run_add,run_one,step_const H s 20 0 live (first here),
      PMF.pure_bind] at seen
    have well : WellFormed (constState s 20 0) := advance_wellFormed ..
    have peak : (constState s 20 0).peak ≤ max s.peak (space s.mem) := by
      change max s.peak (space (s.mem.update 20 0)) ≤ _
      rw [update_zero_eq_erase]
      exact max_le_max le_rfl (space_erase_le ..)
    have time : s.time ≤ (constState s 20 0).time := Nat.le_add_right ..
    exact ⟨Verdict.run_wellFormed H j well seen,
      (peak_le_initial_plus_twice_elapsed H j _ t well seen).trans
        (Nat.add_le_add peak (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left time _)))⟩

/-- All projections refer to the same actual return state and duration. -/
structure Return (H : Program) (s t : State) (l : Locations) (w : ℕ)
    (J : Split.IntInput a b c d) (g : Split.BlockId a b c T) : Prop where
  site : Guest.Placed H s.pc (code s.pc)
  start : s.halted = false
  trace : ∃ v y, Stages l w J g s.mem v y t.mem
  next : t.pc = s.pc+232
  move : Adaptive.Move H (writes l.pad T d) (charge a b c l.pad T d w s.pc) s t
    ⟨ticks T d,t.time-s.time⟩
  span : ∀ L, s.pc+232 ≤ L → Span (window a b c l.pad T d w) L H s t (ticks T d)

/-- No premise about the surrounding program or initial workspace values
other than the placement and the input ABI. -/
theorem placed (a0 : Input l w J g s.mem) (live : s.halted = false)
    (here : Guest.Placed H s.pc (code s.pc)) : ∃ t, Return H s t l w J g := by
  obtain ⟨v,y,u,e⟩ := stages a0
  obtain ⟨t,mem,pc,running,spans⟩ := e.full.steps s rfl
  subst u
  have span := spans H live here (s.pc+232) le_rfl
  have member : t ∈ (run H (ticks T d) s).support := by rw [span.run,PMF.mem_support_pure_iff]
  have mono := FasterSVP.RAM.run_time_mono H _ _ _ member
  refine ⟨t,here,live,⟨v,y,e⟩,pc,?_,spans H live here⟩
  rw [charge_unit]
  exact ⟨⟨span.run,running live,(Nat.add_sub_of_le mono).symm,e.full.writes H s rfl live here⟩,
    le_rfl,Nat.sub_le_iff_le_add'.mpr span.time⟩

namespace Return
variable (r : Return H s t l w J g)
include r

theorem entry : Input l w J g s.mem := by
  obtain ⟨_,_,e⟩ := r.trace
  exact e.entry

theorem result : Result l w J g t.mem := by
  obtain ⟨_,_,e⟩ := r.trace
  exact e.result

theorem exactRun :
    ExactRun (window a b c l.pad T d w) text s.mem t.mem (ticks T d) (writes l.pad T d) := by
  obtain ⟨_,_,e⟩ := r.trace
  exact e.full

theorem run_eq : run H (ticks T d) s = PMF.pure t := r.move.path.run_eq

theorem live : t.halted = false := r.move.path.live

theorem frame : SameOutside (writes l.pad T d) s.mem t.mem := r.move.frame

theorem written : PrefixIn text s.mem (ticks T d) (writes l.pad T d) := r.exactRun.writes

theorem prefix_writes : WritePrefix H s (ticks T d) (writes l.pad T d) := r.move.path.writes

theorem accesses : Chunks.Follows H s (accessLog l J g) := by
  obtain ⟨_,_,e⟩ := r.trace
  exact e.accesses H s rfl r.start r.site

theorem access_at {j : ℕ} (hj : j < ticks T d) {z : State} (hz : z ∈ (run H j s).support) :
    Chunks.indirect z.mem H[z.pc]? = (accessLog l J g)[j]'(by rw [accessLog_length]; exact hj) :=
  r.accesses j _ z hz

theorem library : Runs (window a b c l.pad T d w) text s.mem (ticks T d) (writes l.pad T d)
    (fun u => u = t.mem ∧ Result l w J g u) :=
  r.exactRun.runs ⟨rfl,r.result⟩

/-- The caller descriptors, all original coordinates, and the untouched
clean bank survive at every tick, including inside either nested loop. -/
theorem prefix_frame {j : ℕ} (hj : j ≤ ticks T d) {z : State} (hz : z ∈ (run H j s).support) :
    SameOutside (writes l.pad T d) s.mem z.mem ∧ Input l w J g z.mem :=
  let fr := r.prefix_writes.frame j hj z hz
  ⟨fr,r.entry.keep fr⟩

theorem well_peak : WellFormed t ∧ t.peak ≤ max s.peak (space s.mem) + 2*(t.time-s.time) :=
  after_first r.site r.start (show 0 < ticks T d by rw [ticks_eq]; omega)
    (by rw [r.run_eq,PMF.mem_support_pure_iff])

theorem time_le : t.time ≤ s.time + (charge a b c l.pad T d w s.pc).time :=
  r.move.path.time.le.trans (Nat.add_le_add_left r.move.bound.2 _)

theorem cost {B L : ℕ} (sizes : Sizes a b c l.pad T d B) (hl : s.pc.size ≤ L) :
    ticks T d ≤ 184*T^2*(d+1) ∧
    t.time ≤ s.time + 920*T^2*(d+1)*(scale w B L)^2 ∧
    t.peak ≤ max s.peak (space s.mem) + 2*(920*T^2*(d+1)*(scale w B L)^2) := by
  have pay := polynomial r.entry.pos sizes hl w
  have dt : t.time-s.time ≤ 920*T^2*(d+1)*(scale w B L)^2 := r.move.bound.2.trans pay.2
  exact ⟨ticks_le r.entry.pos d,Nat.sub_le_iff_le_add'.mp dt,
    r.well_peak.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ dt) _)⟩

theorem resume (fuel : ℕ) : run H (ticks T d+fuel) s = run H fuel t := by
  rw [run_add,r.run_eq,PMF.pure_bind]

end Return

#print axioms placed
#print axioms Return.access_at
#print axioms Return.library
#print axioms Return.prefix_frame
#print axioms Return.well_peak
#print axioms Return.cost

end CVPRelease.FullTile
