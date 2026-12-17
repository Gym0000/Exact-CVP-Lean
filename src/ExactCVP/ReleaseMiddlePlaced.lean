import ExactCVP.ReleaseMiddlePass

/-! Actual charged execution at arbitrary placement in a larger program.
The write prefix also protects both source columns and the unused output
capacity at every intermediate clock. -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Middle

open Chronology
open Slots (Exact)

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {w : Window} {u n k j : ℕ} {p : Bases} {m v : Memory}
    {a : Layout u} {side : Fin u → Bool} {s : Bank u} {hs : List (Hit u)}
    {i x y : Fin u} {b : Bool}

variable {P : Program} {z : State} {L : ℕ}

theorem unused (sp : Space w p u) (fr : SameOutside (footprint p a side) m v)
    (offset : ℕ) (lo : 3*(middlePass a side).out.length ≤ offset) (hi : offset < 3*u) :
    v (p.out+offset) = m (p.out+offset) := by
  have high := sp.outHigh
  have sep := sp.regions
  unfold apart at sep
  exact fr _ (by rw [footprint, mem_writes, mem_regs]; omega)

def Protected (p : Bases) (a : Layout u) (side : Fin u → Bool) (m v : Memory) : Prop :=
  Input p a side v ∧ ∀ q, 3*(middlePass a side).out.length ≤ q → q < 3*u →
    v (p.out+q) = m (p.out+q)

theorem protect (sp : Space w p u) (data : Input p a side m)
    (fr : SameOutside (footprint p a side) m v) : Protected p a side m v :=
  ⟨data.frame sp (fr.mono footprint_sub), unused sp fr⟩

theorem middle_sources (sp : Space w p u) (data : Input p a side z.mem)
    (bounded : WritePrefix P z k (footprint p a side)) :
    ∀ l ≤ k, ∀ v ∈ (run P l z).support, Protected p a side z.mem v.mem :=
  fun l hl v hv => protect sp data (bounded.frame l hl v hv)

/-- The exact step count is shared by the machine run, the time bound,
the final result, the frame and the transient-write certificate. -/
theorem middle_placed (sp : Space w p u) (data : Input p a side z.mem)
    (live : z.halted = false) (atPC : At P z.pc (fragment ctl (lowered middle) z.pc))
    (limit : z.pc+(lowered middle).size ≤ L) :
    ∃ r, Groups.Returned w L P z middle (ticks a side) (footprint p a side)
      (Result p a side) r (ticks a side) ∧
      r.time ≤ z.time + w.unit L * (53*u+13) ∧
      ∀ l ≤ ticks a side, ∀ v ∈ (run P l z).support, Protected p a side z.mem v.mem := by
  obtain ⟨r,path⟩ := (middle_exact sp data).placed live atPC limit
  have cost := (ticks_le a side).trans (linear u)
  exact ⟨r,path,path.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _),
    middle_sources sp data path.writes⟩

end CVPRelease.Middle
