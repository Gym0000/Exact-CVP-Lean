import ExactCVP.ReleaseRootPassRegions

/-! Arbitrary placement, source protection, high memory and the relative charge. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.RootPass

open Chronology
open Slots (Exact)
open Middle (Bases byHome slot)

variable {w : Window} {u B b k j n : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {f : Fin u → ℕ}
    {i l x y : Fin u} {d e : Bool} {hs : List (Hit u)}

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {P : Program} {s z : State} {L : ℕ}

def allocation (p : Bases) (u B : ℕ) := rg p.tmp (4*u) ∪ rg p.out (3*B)

theorem allocation_card (sp : Space w p u B) :
    (allocation p u B).card = 4*u+3*B := by
  rw [allocation, Finset.card_union_of_disjoint (apart_disjoint sp.regions).symm]
  simp [rg, Nat.card_Ico]

theorem high_subset (p : Bases) (a : Layout u) (side : Fin u → Bool) (B : ℕ) :
    (footprint p a side B).filter (fun x => 256 < x) ⊆ allocation p u B := by
  intro q hq
  obtain ⟨mem,hi⟩ := Finset.mem_filter.mp hq
  have h := footprint_sub mem
  rw [mem_writes, mem_regs] at h
  simp only [allocation, Finset.mem_union, mem_rg]
  omega

theorem unused (sp : Space w p u B) (fr : SameOutside (footprint p a side B) m v)
    (q : ℕ) (lo : 3*(rootPass a side B).out.length ≤ q) (hi : q < 3*B) :
    v (p.out+q) = m (p.out+q) := by
  have high := sp.outHigh
  have sep := sp.regions
  unfold apart at sep
  exact fr _ (by rw [footprint, mem_writes, mem_regs]; omega)

def Protected (p : Bases) (a : Layout u) (side : Fin u → Bool) (B : ℕ) (m v : Memory) : Prop :=
  Sources p a side v ∧ ∀ q, 3*(rootPass a side B).out.length ≤ q → q < 3*B →
    v (p.out+q) = m (p.out+q)

theorem sources (sp : Space w p u B) (data : Input p a side B s.mem)
    (bounded : WritePrefix P s k (footprint p a side B)) :
    ∀ j ≤ k, ∀ v ∈ (run P j s).support, Protected p a side B s.mem v.mem := by
  intro j hj v hv
  have fr := bounded.frame j hj v hv
  exact ⟨data.toSources.keep sp (fr.mono footprint_sub),unused sp fr⟩

/-- The placed execution is deterministic and returning. The PC, clocks,
charge, source protection, trace, output and write frame refer to one run. -/
structure Placed (w : Window) (L : ℕ) (P : Program) (s : State) (p : Bases)
    (a : Layout u) (side : Fin u → Bool) (B : ℕ) (z : State) : Prop where
  returned : Groups.Returned w L P s root (ticks a side B) (footprint p a side B)
    (Result p a side B) z (ticks a side B)
  time : z.time ≤ s.time + w.unit L * (44*u+20*B+18)
  observed : Slots.Observed P s (schedule p a side B)
  clocks : (schedule p a side B).length = ticks a side B
  saved : ∀ j ≤ ticks a side B, ∀ v ∈ (run P j s).support, Protected p a side B s.mem v.mem
  flat : WordsAt z.mem p.out (Burst.encode (rootPass a side B).out)
  appends : Middle.inRegion (p.tmp+2*u) (2*u) (schedule p a side B) =
    ((List.finRange u).take (rootPass a side B).events).map (dest p a side)
  output : Middle.inRegion p.out (3*B) (schedule p a side B) =
    List.range' p.out (3*(rootPass a side B).partners)
  space : ((footprint p a side B).filter (fun x => 256 < x)).card ≤ 4*u+3*B

theorem root_placed (sp : Space w p u B) (r : Ranks a f) (data : Input p a side B s.mem)
    (live : s.halted = false) (atPC : At P s.pc (fragment ctl (lowered root) s.pc))
    (limit : s.pc+(lowered root).size ≤ L) :
    ∃ z, Placed w L P s p a side B z := by
  obtain ⟨z,path⟩ := (root_exact sp r data).placed live atPC limit
  obtain ⟨ids,out⟩ := schedule_stores sp r side
  exact ⟨z,path,path.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (ticks_le a side B)) _),
    root_trace sp r data P s rfl live atPC, schedule_length p a side B, sources sp data path.writes,
    path.value.out, ids, out, (Finset.card_le_card (high_subset p a side B)).trans
      (allocation_card sp).le⟩

/-- With only addresses, counts, side bits and IDs as operands, the same
machine can use a window with zero extra payload width. -/
def narrow (w : Window) : Window := { w with width := 0 }

theorem Space.narrow (sp : Space w p u B) : Space (RootPass.narrow w) p u B :=
  ⟨sp.homeHigh,sp.flagsHigh,sp.outHigh,sp.tmpHigh,sp.homeEnd,sp.flagsEnd,sp.outEnd,
    sp.tmpEnd,sp.sources,sp.homeOut,sp.flagsOut,sp.homeTmp,sp.flagsTmp,sp.regions⟩

def logCharge (hi L : ℕ) :=
  let A := addressBits (max hi L)
  1 + 3*A + (A+3)^2

theorem narrow_unit (w : Window) (L : ℕ) : (narrow w).unit L = logCharge w.hi L := by
  simp [Window.unit, Window.env, narrow, price, logCharge, Nat.add_assoc]

/-- No dependence on payload width, unused dirty values, or elapsed time
at entry. Determinism identifies the executions for the two envelopes. -/
theorem Placed.log_time (path : Placed w L P s p a side B z)
    (sp : Space w p u B) (r : Ranks a f) (data : Input p a side B s.mem)
    (live : s.halted = false) (atPC : At P s.pc (fragment ctl (lowered root) s.pc))
    (limit : s.pc+(lowered root).size ≤ L) :
    z.time ≤ s.time + logCharge w.hi L * ticks a side B := by
  obtain ⟨v,hv⟩ := root_placed sp.narrow r data live atPC limit
  have eq : z = v := (PMF.mem_support_pure_iff _ _).mp (by
    rw [← hv.returned.span.run, path.returned.span.run]
    simp)
  rw [eq, ← narrow_unit]
  exact hv.returned.time

end CVPRelease.RootPass
