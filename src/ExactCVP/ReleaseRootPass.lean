import ExactCVP.ReleaseBurst
import ExactCVP.ReleaseMiddle
import ExactCVP.ReleaseRootPassResult

/-!
# Chronological root pass on the word RAM

`root` is a fixed, coin-free text. It clears the two count lanes, then
visits original IDs until either the quota or the input is exhausted.
Each visit calls `Burst.burst` at the start of the opposite ID segment
and appends the trigger on its own side, including the final clipped visit.

## Interface

* Registers 202 and 204 supply u and B. Registers 207, 208, 209 and 221
  point to the home column, side column, output and scratch, respectively.
  The two resident columns are indexed by original ID. Side 0 is left.
* `Space` requires four disjoint high intervals, in any order, of lengths
  u, u, 3*B and 4*u. All exclusive ends are at most w.hi. Scratch consists
  of left and right counts followed by left and right ID arrays, each
  of length u. Neither scratch nor output needs initialization.
* Register 202 returns the number of consumed IDs, 204 the remaining quota
  and 205 the next free output word. Register 30 retains u. The volatile
  cells are 20 through 33, 200 through 205 and control cell 256.
* The result list is exactly the concatenation of the retained triples
  in chronological order. Each triple holds the trigger, left and right IDs.
  `Result.read` gives pointwise access. `Result.counted` reads back the
  consumed prefix counts and `Result.stored` reads back the IDs.
  `events_run` handles arbitrary repeated payloads.
* `root_run` and `physical_root` take the canonical table. `partition_run`
  accepts a Slots certificate. `buildAndRoot_placed` exposes the actual join
  state after the ordered dictionary scan. `sortAndRoot_run` prepends radix.
* The root cost is exactly 12*u + 32*events + 20*partners + 18 instructions.
  `Physical` includes the exact Runs witness, charged return, address trace,
  write prefix, source protection and log price. The ID stores are distinct.
  ID loads are precisely the earlier occurrences of the retained pairs.

## Local check order

Use the ReleaseRootPass stem with suffixes History, Code, Memory, Append,
Store, Read, Control, Call, Round, Loop, Clear, Pass, Schedule, Access, Trace,
Regions, Placed, Caller, Build, Sort, Cases, Dest, Loads, Partition, Result,
then this entry point, Tests and Axioms.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.RootPass

open Chronology
open Slots (Exact)
open Middle (Bases byHome slot)

variable {w : Window} {u B L src dst : ℕ} {p : Bases} {side : Fin u → Bool}
    {f : Fin u → ℕ} {ys : List (Fin u)} {P : Program} {s : State}

theorem root_size : (lowered root).size = 73 := rfl

/-- No sorted stream, key widths, dynamic occupancy bounds or pre-cleared
buffers are needed when the canonical dictionary is resident. -/
theorem physical_root (sp : Space w p u B) (data : Input p (byHome f) side B s.mem)
    (live : s.halted = false) (code : At P s.pc (fragment ctl (lowered root) s.pc))
    (limit : s.pc+73 ≤ L) :
    ∃ z, Physical w L P s p (byHome f) side B z :=
  physical_ranked sp (canonical f) data live code limit

/-- Reuse the actual home words, argument registers and partition returned
by the dictionary scan. -/
theorem physical_after_slots (sp : Space w p u B) (extra : Extra p side B s.mem)
    (dict : Slots.Result src dst p.home f ys s.mem) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered root) s.pc)) (limit : s.pc+73 ≤ L) :
    ∃ z, Physical w L P s p (byHome f) side B z :=
  physical_ranked sp (of_partition dict.partition) (from_slots extra dict) live code limit

end CVPRelease.RootPass
