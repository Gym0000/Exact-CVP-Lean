import ExactCVP.ReleaseDownStartSetup

/-! # One placed path, including the frame of every physical prefix -/

namespace CVPRelease.DownStart

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open RSA.RAM.Lib.Build (Trace)
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis Coeff)
open LevelReuse (Cache)
open PickScan (Fraction)
open WindowStep (inputBits)
open Spine (plan)
open SpineRAM (top)
open FlagImage (Local)

variable {m n a d g L j : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {sq : Fin n → ℚ} {entry mid z : State} {P : Program}

def writes (d len : ℕ) := Transfers.touched links ∪ SpineRAM.writes d len

def window (a d : ℕ) (C : Cache n) (p : Fraction) :=
  SpineRise.common (ScheduleRAM.window (setupWidth a d n (inputBits C p)))
    (SpineRAM.workspace a d C p)

def fuel (sq : Fin n → ℚ) (s : ℚ) (C : Cache n) (p : Fraction) :=
  9 + SpineRAM.fuel sq s C p

def steps (n F : ℕ) := 9 + SpineRAM.steps n F

/-- The address of the cursor enters this bound only via its binary length. -/
def cost (a d n F L : ℕ) :=
  (28 + (setupWidth a d n F + 12)^2)*9 +
    SpineRAM.polynomial n n.size F (SpineRAM.address a d n L)

theorem cost_eq (a d n F L : ℕ) :
    cost a d n F L = (28 + (n.size+a.size+d.size+F+12)^2)*9 +
      SpineRAM.polynomial n n.size F (2*a.size+5*n.size+L.size+32+d.size) := rfl

theorem frame_of_writes {l : ℕ} (h : SameOutside (writes d l) u v) :
    Earlier d u v ∧ ∀ r, 257 ≤ r → top d l ≤ r → v r = u r := by
  constructor
  · intro r lo hi
    apply h
    rw [writes,Finset.mem_union,mem_setup,SpineRAM.mem_writes,SpineRAM.mem_bank,
      NextNorm.mem_writes]
    omega
  · intro r lo hi
    apply h
    rw [writes,Finset.mem_union,mem_setup,SpineRAM.mem_writes,SpineRAM.mem_bank,
      NextNorm.mem_writes]
    omega

theorem Metadata.down {l : ℕ} (h : Metadata m n g D d a u) (hd : 257 ≤ d)
    (fr : SameOutside (SpineRAM.writes d l) u v) : Metadata m n g D d a v := by
  have keep (r : ℕ) (lo : 160 ≤ r) (hi : r ≤ 169) : v r = u r := by
    apply fr
    rw [SpineRAM.mem_writes, SpineRAM.mem_bank, NextNorm.mem_writes]
    omega
  exact ⟨(keep _ (by decide) (by decide)).trans h.ambient,
    (keep _ (by decide) (by decide)).trans h.rank,
    (keep _ (by decide) (by decide)).trans h.columns,
    (keep _ (by decide) (by decide)).trans h.scale,
    (keep _ (by decide) (by decide)).trans h.origin,
    (keep _ (by decide) (by decide)).trans h.base⟩

/-- The same intermediate state is the return of the nine transfers and
the actual entry to the full 230-instruction image. -/
structure Placed (X : Data m n) (y : Column m) (D : ℤ) (g a d : ℕ)
    (sq : Fin n → ℚ) (s : ℚ) (p : Fraction)
    (P : Program) (entry mid z : State) (L : ℕ) : Prop where
  input : Input X y D g a d p entry.mem
  site : At P entry.pc (program entry.pc)
  start : ScheduleRAM.Return P (Transfers.ops links)
    (setupWidth a d n (inputBits (cache D X y) p)) 9 (Transfers.touched links) entry mid
  installed : Installed m n g D a d (cache D X y) p mid.mem
  down : SpineRAM.Placed a d sq s (cache D X y) p P mid z L

theorem placed (rep : GramRebase.Represents X y D A t) (ind : LinearIndependent ℚ A.col)
    (pos : 0 < s) (val : (p.num : ℚ) / p.den = s)
    (x : Input X y D g a d p entry.mem) (live : entry.halted = false)
    (site : At P entry.pc (program entry.pc)) (lim : entry.pc+239 ≤ L) :
    ∃ mid z, Placed X y D g a d (gsLengthSq A) s p P entry mid z L := by
  have here : At P entry.pc (Transfers.program links entry.pc) := site.first
  obtain ⟨mid,r,_,copied⟩ := Transfers.execute links_valid x.bounded live here
  have ports := install x copied r.frame
  have pc : mid.pc = entry.pc+9 := r.next
  have call : At P mid.pc (SpineRAM.program mid.pc) := by rw [pc]; exact site.second
  obtain ⟨z,_,go⟩ := SpineRAM.placed rep ind x.layout.spine pos val ports.ports ports.cursor r.live
  exact ⟨mid,z,x,site,r,ports,go P call L (by rw [pc]; exact lim)⟩

namespace Placed

variable (h : Placed X y D g a d sq s p P entry mid z L)
include h

theorem trace :
    Trace (window a d (cache D X y) p) (writes d (plan sq s n).length)
      text entry.mem z.mem (fuel sq s (cache D X y) p) := by
  have first := h.start.checked.exactRun h.start.len
  have tr : Trace (ScheduleRAM.window (setupWidth a d n (inputBits (cache D X y) p)))
      (Transfers.touched links) setup entry.mem mid.mem 9 :=
    ⟨first.steps,first.frame,first.writes⟩
  have one := SpineRise.lift_trace (V := window a d (cache D X y) p) tr
    (le_max_left ..) (le_max_left ..)
  have two := SpineRise.lift_trace (V := window a d (cache D X y) p) h.down.proof.path
    (le_max_right ..) (le_max_right ..)
  exact (one.mono Finset.subset_union_left).seq (two.mono Finset.subset_union_right)

theorem path : run P (fuel sq s (cache D X y) p) entry = PMF.pure z :=
  SpineRAM.join_run h.start.run_eq h.down.span.run

theorem next : z.pc = entry.pc+239 := by rw [h.down.pc,h.start.next]

theorem count : fuel sq s (cache D X y) p ≤ steps n (inputBits (cache D X y) p) :=
  Nat.add_le_add_left h.down.count 9

theorem time : z.time ≤ entry.time + cost a d n (inputBits (cache D X y) p) L := by
  rw [cost,← SpineRAM.polynomial_eq,← Nat.add_assoc]
  exact h.down.time.trans (Nat.add_le_add_right h.start.paid _)

theorem paid : Local P entry z (cost a d n (inputBits (cache D X y) p) L) := by
  have inRun : z ∈ (run P (fuel sq s (cache D X y) p) entry).support := by rw [h.path]; simp
  exact ⟨⟨_,Nat.le_of_add_le_add_left
    ((PublicCopy.live_ticks inRun h.down.awake).trans h.time),h.path⟩,h.time,h.down.awake⟩

theorem stores :
    WritePrefix P entry (fuel sq s (cache D X y) p) (writes d (plan sq s n).length) :=
  h.trace.writes P entry rfl h.start.start h.site

theorem prefix_frame (hj : j ≤ fuel sq s (cache D X y) p) {e : State}
    (he : e ∈ (run P j entry).support) :
    SameOutside (writes d (plan sq s n).length) entry.mem e.mem ∧
    Earlier d entry.mem e.mem ∧ e.mem 257 = entry.mem 257 ∧
    GramRAM.Packed e.mem g X y ∧ CacheRAM.Materialized a (cache D X y) e.mem ∧
    Guest.Clean (top d (plan sq s n).length) e.mem := by
  have fr := h.stores.frame j hj e he
  obtain ⟨old,upper⟩ := frame_of_writes fr
  have high := h.input.layout.high
  have cols := h.input.layout.columns
  have low := h.input.layout.base
  have last := h.input.layout.cacheEnd
  refine ⟨fr,old,old 257 le_rfl (by omega),
    old.packed (by omega) h.input.layout.packedEnd h.input.packed,
    SpineRAM.cache_keep h.input.resident (fun _ lo hi => old _ (by omega) (by omega)),?_⟩
  intro r hr
  have lo : d ≤ r := (Nat.le_add_right ..).trans hr
  exact (upper r (by omega) hr).trans (h.input.clean _ lo)

/-- In particular a mid-loop back edge never invalidates the saved metadata. -/
theorem prefix_metadata (hj : j ≤ SpineRAM.fuel sq s (cache D X y) p) {e : State}
    (he : e ∈ (run P (9+j) entry).support) :
    Metadata m n g D d a e.mem := by
  rw [h.start.resume] at he
  exact h.installed.metadata.down h.down.layout.dest (h.down.stores.frame j hj e he)

end Placed

#print axioms fuel
#print axioms cost
#print axioms placed
#print axioms Placed.trace
#print axioms Placed.prefix_frame
#print axioms Placed.prefix_metadata
#print axioms Placed.paid
end CVPRelease.DownStart
