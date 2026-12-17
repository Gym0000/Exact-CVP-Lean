import ExactCVP.ReleaseChronology
import ExactCVP.ReleaseSlots
import ExactCVP.SortZero
import ExactCVP.ReleaseMiddleResult
import ExactCVP.ReleaseMiddleClaims

/-!
# Physical MIDDLE on an original-order stream

`middle` is a closed, deterministic LinftySVP text. Use `middle_run` for
composition or `physical_middle` for a charged returning execution at an
arbitrary program counter. No key ordering or exactness is required for
the equality with `Chronology.middlePass`.

## Calling convention

* 202 holds the length u. Register 207 points to the u original-order
  home words and 208 points to the u original-order side words (0 left,
  1 right). Register 209 points to space for 3*u output words.
* Register 221 points to 2*u scratch words, first the left lane and then
  the right. Each region starts above 257, the four regions are disjoint
  and their exclusive ends are at most w.hi. Their order is unrestricted.
* Only the five arguments and the two source arrays have entry conditions.
  Registers 20 through 32 and control cell 256 are volatile. Register 22
  returns the count. All five arguments and both source arrays survive.
* Output record l starts at out+3*l and contains raw trigger, left and
  right IDs. Unused output capacity is protected at every clock. Scratch
  retains first IDs plus one, with zero for absence. `Result.wordsAt`,
  `Result.read`, `Result.first` and `Result.endpoints` give the readback laws.

The text takes exactly 32*u + 10*stores + 21*hits + 13 steps, including
physical clearing. There are at most u first stores and twice the hit
count is at most the number of first stores. The uniform bound is 53*u+13
steps, charged at w.unit L each. `schedule_indirect` exposes all effective
loads and stores in order, including the descending clear.

## Callers

`events_run` gives the keyed semantics at both original IDs and payloads.
`partition_run` and `after_slots_run` accept the checked dictionary.
`buildAndMiddle_run` includes the dictionary scan on ordered IDs.
`sortAndMiddle_perm_run` also includes radix sorting from any ID permutation.
Their additional register and space contracts are in `CallerSpace`,
`Groups.Input` and `Radix.Args`. The sort reads its bit count in 206.

## Local build order

Use the ReleaseMiddle stem with suffixes Model, Code, Memory, Control,
Clear, Read, Write, Emit, Visit, Loop, First, Pass, Placed, Dictionary,
Caller, Sort, Cases, Result, Schedule, Access, Trace, Stores, Claims, then
this entry point. Tests and Axioms can be checked afterwards.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Middle

open Chronology
open Slots (Exact)

variable {w : Window} {u L : ℕ} {p : Bases} {a : Layout u} {side : Fin u → Bool}
    {P : Program} {z r : State}

/-- One concrete execution with the exact path length, the paid price
bound, the ordered access trace and the preservation guarantees. -/
structure Placed (w : Window) (L : ℕ) (P : Program) (z : State) (p : Bases)
    (a : Layout u) (side : Fin u → Bool) (r : State) : Prop where
  returned : Groups.Returned w L P z middle (ticks a side) (footprint p a side)
    (Result p a side) r (ticks a side)
  time : r.time ≤ z.time + w.unit L * (53*u+13)
  observed : Slots.Observed P z (schedule p a side)
  clocks : (schedule p a side).length = ticks a side
  sources : ∀ l ≤ ticks a side, ∀ v ∈ (run P l z).support, Protected p a side z.mem v.mem
  flat : WordsAt r.mem p.out (words (middlePass a side).out)
  output : inRegion p.out (3*u) (schedule p a side) =
    List.range' p.out (3*(middlePass a side).out.length)
  firstStores : (inRegion p.tmp (2*u) (scanAccess p a side)).Nodup
  distinct : ((middlePass a side).out.map fun t => a.home t.1).Nodup
  size : 2*(middlePass a side).out.length ≤ u

/-- Full placed theorem on an arbitrary chronological layout with dirty
scratch and destination. The placement need only contain this fragment. -/
theorem physical_middle (sp : Space w p u) (data : Input p a side z.mem)
    (live : z.halted = false) (atPC : At P z.pc (fragment ctl (lowered middle) z.pc))
    (limit : z.pc+(lowered middle).size ≤ L) :
    ∃ r, Placed w L P z p a side r := by
  obtain ⟨r,path,paid,saved⟩ := middle_placed sp data live atPC limit
  exact ⟨r,path,paid,middle_trace sp data P z rfl live atPC,schedule_length p a side,
    saved,path.value.wordsAt,output_stores sp a side,(scratch_once sp a side).1,
    middle_nodup a side,twice_hits_le a side⟩

/-- Placed continuation from the actual memory returned by Slots.scan. -/
theorem physical_after_slots {src dst : ℕ} {f : Fin u → ℕ} {ys : List (Fin u)}
    (sp : Space w p u) (extra : Extra p side z.mem) (dict : Slots.Result src dst p.home f ys z.mem)
    (live : z.halted = false) (atPC : At P z.pc (fragment ctl (lowered middle) z.pc))
    (limit : z.pc+(lowered middle).size ≤ L) :
    ∃ r, Placed w L P z p (byHome f) side r ∧ KeyedResult p (byHome f) side f r.mem := by
  have data : Input p (byHome f) side z.mem :=
    ⟨extra,dict.saved.rows,dict.saved.table,dict.stored⟩
  obtain ⟨r,placed⟩ := physical_middle sp data live atPC limit
  exact ⟨r,placed,placed.returned.value.keyed (byHome_exact f)⟩

end CVPRelease.Middle
