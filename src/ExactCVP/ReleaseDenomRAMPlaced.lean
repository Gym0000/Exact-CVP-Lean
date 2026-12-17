import ExactCVP.ReleaseDenomRAMAccess

/-!
# Placement, real charge, prefix frames and deterministic continuation

The log price includes both effective addresses and relocated jump targets.
The program counter bound may be chosen after the return state is fixed.
-/

namespace CVPRelease.DenomRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun Observed)

variable {W : Window} {m u : Memory} {s dst l w : ℕ} {q : Fin l → Pair}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm (WellFormed peak_le_initial_plus_twice_elapsed)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)

variable {P : Program} {x y z : State} {L : ℕ}

/-- An explicit caller can take the smallest high-water mark covering both
data regions. The pointer field of the pricing window is never read. -/
def window (hi b : ℕ) : Window := ⟨258, hi, b, by decide⟩

/-- Executable address width used in the closed form of the charge. -/
def addrLen (a : ℕ) := if a = 0 then 0 else a.log2 + 1

theorem addrLen_eq (a : ℕ) : addrLen a = addressBits a := by
  change addrLen a = a.size
  unfold addrLen
  split
  · subst a
    rfl
  · rename_i h
    exact Nat.le_antisymm (Nat.lt_size.mpr (Nat.log2_self_le h))
      (Nat.size_le.mpr Nat.lt_log2_self)

def charge (hi L b l : ℕ) : ℕ :=
  let a := addrLen (max hi L)
  (1 + 3*a + (b+a+3)*(b+a+3)) * (22*l + 10)

theorem charge_eq (W : Window) (L l : ℕ) :
    W.unit L * ticks l = charge W.hi L W.width l := by
  rw [ticks_eq, charge, addrLen_eq, Window.unit, price, pow_two]
  rfl

/-- In particular, the price is polynomial in the two logarithmic address
bounds, the pair count and the maximum input magnitude width. -/
theorem charge_bound (hi L l w : ℕ) :
    charge hi L (l*w) l ≤
      (1 + 3*(addressBits hi + addressBits L) +
        (l*w + (addressBits hi + addressBits L) + 3)^2) * (22*(l+1)) := by
  have addr : addressBits (max hi L) ≤ addressBits hi + addressBits L := by
    rcases le_total hi L with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  rw [charge, addrLen_eq, pow_two]
  gcongr
  omega

/-- A live breakpoint on the *same* placed run. The frame of the second
part keeps register 220 fixed at every subsequent instruction. -/
structure Cut (W : Window) (P : Program) (x y z : State)
    (s dst : ℕ) (q : Fin l → Pair) : Prop where
  mid : y.pc = x.pc + 14
  live : y.halted = false
  acc : Multiplied s dst q y.mem
  first : run P (firstTicks l) x = PMF.pure y
  second : run P (secondTicks l) y = PMF.pure z
  startWrites : WritePrefix P x (firstTicks l) firstWrites
  endWrites : WritePrefix P y (secondTicks l) (secondWrites dst l)
  layout : Layout W s dst l

theorem Cut.preserved (h : Cut W P x y z s dst q) {k : ℕ} (hk : k ≤ secondTicks l)
    {v : State} (hv : v ∈ (run P k y).support) : v.mem 220 = (product q : ℤ) := by
  have := h.layout.dstLow
  exact (h.endWrites.frame k hk v hv 220 (by rw [mem_second]; omega)).trans h.acc.live.acc

/-- A complete placement certificate for the same two-pass execution. -/
structure Placed (W : Window) (P : Program) (x z : State)
    (s dst : ℕ) (q : Fin l → Pair) : Prop where
  pc : z.pc = x.pc + 30
  live : z.halted = false
  result : Written s dst q z.mem
  cut : ∃ y, Cut W P x y z s dst q
  span : ∀ L, x.pc + 30 ≤ L → Span W L P x z (ticks l)
  targets : WritePrefix P x (ticks l) (writes dst l)
  accesses : Chunks.Follows P x (schedule s dst q)

theorem placed_of_payload (lay : Layout W s dst l) (input : Ready s dst q x.mem)
    (wide : payload q ≤ (W.env 0).width)
    (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    ∃ z, Placed W P x z s dst q := by
  obtain ⟨a, first, done⟩ := pass1_exact lay input wide
  obtain ⟨b, second, out⟩ := pass2_exact lay done wide
  obtain ⟨y, hy, pc, running, spans⟩ := first.steps x rfl
  obtain ⟨z, hz, exit, going, rest⟩ := second.steps y hy
  have place : At P x.pc (fragment ctl (lowered (.seq pass1 pass2)) x.pc) := here
  have p1 := place.first
  have p2 : At P y.pc (fragment ctl (lowered pass2) y.pc) := pc ▸ place.second
  have left := spans P live p1
  have right := rest P (running live) p2
  have path1 := (left _ le_rfl).run
  have path2 := (right _ le_rfl).run
  have pre := first.writes P x rfl live p1
  have post := second.writes P y hy (running live) p2
  change y.pc = x.pc + 14 at pc
  change z.pc = y.pc + 16 at exit
  refine ⟨z, by omega, going (running live), hz.symm ▸ out,
    ⟨y, pc, running live, hy.symm ▸ done, path1, path2, pre, post, lay⟩, ?_,
    writePrefix_append path1 (writePrefix_mono pre Finset.subset_union_left)
      (writePrefix_mono post second_subset), denom_accesses lay input wide P x rfl live here⟩
  intro L limit
  exact (left L (by change x.pc + 14 ≤ L; omega)).join
    (right L (by change y.pc + 16 ≤ L; omega))

theorem denom_placed (lay : Layout W s dst l) (input : Ready s dst q x.mem)
    (fit : Fits w q) (width : l*w ≤ W.width)
    (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    ∃ z, Placed W P x z s dst q :=
  placed_of_payload lay input (fits_env fit width) live here

namespace Placed

variable (h : Placed W P x z s dst q)
include h

theorem law : run P (ticks l) x = PMF.pure z := (h.span _ le_rfl).run

theorem member : z ∈ (run P (ticks l) x).support := by rw [h.law]; simp

theorem frame_at {k : ℕ} (hk : k ≤ ticks l) {v : State} (hv : v ∈ (run P k x).support) :
    SameOutside (writes dst l) x.mem v.mem :=
  h.targets.frame _ hk _ hv

theorem frame : SameOutside (writes dst l) x.mem z.mem := h.frame_at le_rfl h.member

theorem live_at {k : ℕ} (hk : k ≤ ticks l) {v : State} (hv : v ∈ (run P k x).support) :
    v.halted = false := by
  by_contra bad
  have halted := Bool.eq_true_of_not_eq_false bad
  have later : v ∈ (run P (ticks l) x).support := by
    rw [← Nat.add_sub_of_le hk, run_add]
    apply (PMF.mem_support_bind_iff ..).mpr
    exact ⟨v, hv, by rw [LinftySVP.Algorithm.run_halted P _ v halted]; simp⟩
  rw [h.law, PMF.mem_support_pure_iff] at later
  exact bad (later.symm ▸ h.live)

theorem resume (fuel : ℕ) : run P (ticks l + fuel) x = run P fuel z := by
  rw [run_add, h.law, PMF.pure_bind]

theorem time (limit : x.pc + 30 ≤ L) : z.time ≤ x.time + charge W.hi L W.width l := by
  rw [← charge_eq]
  exact (h.span _ limit).time

theorem peak (limit : x.pc + 30 ≤ L) (wf : WellFormed x) :
    z.peak ≤ x.peak + 2 * charge W.hi L W.width l := by
  have := h.time limit
  have := peak_le_initial_plus_twice_elapsed P _ x z wf h.member
  omega

end Placed

/-- No caller-supplied width or address ceiling is needed. The window is
computed here for the proof of charge alone. -/
theorem charged (src : 257 < s) (dest : 257 < dst)
    (sep : Disjoint (rg s (2*l)) (rg dst l))
    (input : Ready s dst q x.mem) (fit : Fits w q)
    (live : x.halted = false) (here : At P x.pc (code x.pc)) :
    let hi := max (s+2*l) (dst+l)
    ∃ z, Placed (window hi (l*w)) P x z s dst q ∧
      run P (ticks l) x = PMF.pure z ∧
      z.time ≤ x.time + charge hi (x.pc+30) (l*w) l ∧
      (WellFormed x → z.peak ≤ x.peak + 2 * charge hi (x.pc+30) (l*w) l) ∧
      (∀ k ≤ ticks l, ∀ v ∈ (run P k x).support, SameOutside (writes dst l) x.mem v.mem) ∧
      ∀ fuel, run P (ticks l + fuel) x = run P fuel z := by
  intro hi
  have lay : Layout (window hi (l*w)) s dst l :=
    ⟨src, dest, le_max_left .., le_max_right .., sep⟩
  obtain ⟨z, h⟩ := denom_placed lay input fit le_rfl live here
  exact ⟨z, h, h.law, h.time le_rfl, h.peak le_rfl, fun _ hk _ hv => h.frame_at hk hv, h.resume⟩

#print axioms addrLen
#print axioms workBits
#print axioms charge
#print axioms denom_placed
#print axioms charged
#print axioms Cut.preserved
#print axioms Placed.resume

end CVPRelease.DenomRAM
