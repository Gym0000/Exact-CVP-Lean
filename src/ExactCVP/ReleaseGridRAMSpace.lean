import ExactCVP.ReleaseGridRAMPlaced

/-! # Sparse peak and live storage at every caller prefix -/

namespace CVPRelease.GridRAM

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open Edge (ExactRun Observed Log)
open Grid (entryBits)

variable {W : Window} {P : Program} {x y z v : State} {s u : Memory}
  {m n g p d l k j : ℕ} {A : Basis m n} {log : Log}

open LinftySVP.Algorithm (space run_one)

theorem writes_card (high : 257 < d) : (writes d l).card = 2*l+19 := by
  have eq : writes d l = (insert 256 (rg 20 18)) ∪ rg d (2*l) := by
    ext a
    rw [mem_writes, Finset.mem_union, Finset.mem_insert, mem_rg, mem_rg]
    omega
  have sep : Disjoint (insert 256 (rg 20 18)) (rg d (2*l)) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    rw [Finset.mem_insert, mem_rg] at ha
    rw [mem_rg] at hb
    omega
  rw [eq, Finset.card_union_of_disjoint sep, Finset.card_insert_of_notMem (by simp)]
  simp [rg, Nat.add_comm]

def extraSpace (hi b l : ℕ) :=
  (2*l+19) * (DenomRAM.addrLen hi + tempBits hi b + 1)

namespace Placed
variable (h : Placed W P x z A p d log)
include h

theorem time_at (le : j ≤ log.length) (hv : v ∈ (run P j x).support) :
    v.time ≤ x.time + charge W.hi (x.pc+96) W.width (ticks m n (entryBits A)) := by
  obtain ⟨y,hy⟩ := (run P (log.length-j) v).support_nonempty
  have mem : y ∈ (run P log.length x).support := by
    rw [← Nat.add_sub_of_le le, run_add]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨v,hv,hy⟩
  rw [h.law, PMF.mem_support_pure_iff] at mem
  subst y
  exact (FasterSVP.RAM.run_time_mono _ _ _ _ hy).trans h.time

theorem space_at (le : j ≤ log.length) (hv : v ∈ (run P j x).support) :
    space v.mem ≤ space x.mem + extraSpace W.hi W.width (count m n (entryBits A)) := by
  have cap : ∀ a ∈ writes d (count m n (entryBits A)), a ≤ W.hi := by
    intro a ha
    have := h.cert.lay.dstHigh
    have := h.cert.lay.dstEnd
    rw [mem_writes] at ha
    omega
  rw [extraSpace, DenomRAM.addrLen_eq, ← writes_card (l := count m n (entryBits A)) h.cert.lay.dstHigh]
  exact DenomRAM.space_frame (h.frame.frame _ le _ hv) cap (h.temps.changed le hv)

theorem peak_at (le : j ≤ log.length) (hv : v ∈ (run P j x).support) :
    v.peak ≤ max x.peak (space x.mem + extraSpace W.hi W.width (count m n (entryBits A))) := by
  induction j generalizing v with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
    exact le_max_left ..
  | succ j ih =>
    have bound := h.space_at le hv
    rw [run_add] at hv
    obtain ⟨w,hw,hv⟩ := (PMF.mem_support_bind_iff _ _ _).mp hv
    rw [run_one] at hv
    exact (DenomRAM.step_peak hv).trans
      (max_le (ih (Nat.le_of_succ_le le) hw) (bound.trans (le_max_right ..)))

theorem peak :
    z.peak ≤ max x.peak (space x.mem + extraSpace W.hi W.width (count m n (entryBits A))) :=
  h.peak_at le_rfl h.member

end Placed

#print axioms extraSpace
#print axioms Placed.peak

end CVPRelease.GridRAM
