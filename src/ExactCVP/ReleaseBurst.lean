import ExactCVP.ReleaseChronology
import ExactCVP.ReleaseSlots
import ExactCVP.Base
import ExactCVP.ReleaseBurstCases

/-!
# One physical chronological root burst

`burst` is a fixed 27-instruction fragment. Registers 200 through 205 hold
the opposite row pointer, row length, incoming ID, side (0 left, 1 right),
remaining quota and first free output pointer. Register 20 returns the count.
The other returns are the reduced quota in 204 and advanced pointer in 205.
Scratch consists of 21 through 25 and control cell 256.

* `raw_run` and `raw_placed` use unit-stride source words and an explicit m.
* `burst_run` and `burst_placed` take the bundled `Input` and require word
  widths only for IDs that actually participate.
* `arrive_run` uses the exact `Chronology.Rows.arrive` value.
* `Placed.partner`, `Placed.suppressed`, `Placed.untouched` and `Placed.unused`
  concern the real machine paths. `schedule_loads` and `schedule_stores`
  extract the ordered address lists. `idle_placed` needs no array at all.
* `burst_then` serves a single text continuation. `Calls.run` and
  `rootScan_bursts` combine repeated placements with the caller's charged
  paths between events. The caller is responsible for the outer scan.

Build the suffixes Code, Trace, Path, Spec, Guard, Payload, Round, Loop,
Run, Access, Placed, Budget, Calls, Batch, Chronology, Cases in that order,
then this file. Tests and Axioms follow the entry point.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace CVPRelease.Burst

variable {w : Window} {u p m B q L : ℕ} {right : Bool} {i : Fin u}
variable {a : Memory} {row : Array (Fin u)} {P : Program} {s : State}

/-- Characterization in unit-stride integer words. -/
theorem rowAt_iff : RowAt a p row ↔
    ∀ k (hk : k < row.size), a (p+k) = (row[k].val : ℤ) := by
  refine ⟨fun data _ hk => data.get hk, ?_⟩
  intro data
  apply Radix.ids_iff.mp
  intro k hk
  rw [Array.getElem_toList]
  exact data k _

/-- Direct RAM contract. All IDs from Fin u fit if u is at most two to the
operand width. The output prefix has exactly three words per retained hit. -/
theorem raw_run (lay : Layout w p m q B) (size : row.size = m)
    (args : Args p m i right B q a)
    (ids : ∀ k (hk : k < row.size), a (p+k) = (row[k].val : ℤ))
    (width : u ≤ 2^(w.env 0).width) :
    Runs w burst a (20*min B m+8) (footprint q (min B m))
      (fun v => Fixed p m i right v ∧ RowAt v p row ∧ Return B q (min B m) v ∧
        WordsAt v q (encode (Chronology.visit row (make right i) B 0).out)) := by
  subst m
  have input : Input p row i right B q a := ⟨args,rowAt_iff.mpr ids⟩
  exact (burst_run lay input (fits_of_size width)).result
    (fun _ _ h => ⟨h.saved,h.data,h.ret,h.out⟩)

/-- The same interface at any live program counter. The time and width
bounds, write prefix, output and clock-by-clock observations refer to the
same 20 * min B m + 8 steps. -/
theorem raw_placed (lay : Layout w p m q B) (size : row.size = m)
    (args : Args p m i right B q s.mem)
    (ids : ∀ k (hk : k < row.size), s.mem (p+k) = (row[k].val : ℤ))
    (width : u ≤ 2^(w.env 0).width) (live : s.halted = false)
    (code : At P s.pc (fragment ctl (lowered burst) s.pc)) (limit : s.pc+27 ≤ L) :
    ∃ z, Placed w L P s p row i right B q z ∧
      Span w L P s z (20*min B m+8) ∧ ReadBound P s (20*min B m+8) p (min B m) ∧
      PrefixIn burst s.mem (20*min B m+8) (footprint q (min B m)) ∧
      SameOutside (footprint q (min B m)) s.mem z.mem := by
  subst m
  have input : Input p row i right B q s.mem := ⟨args,rowAt_iff.mpr ids⟩
  obtain ⟨z,h⟩ := burst_placed lay input (fits_of_size width) live code (L := L) limit
  exact ⟨z,h,h.span,h.reads,h.prefixIn,h.frame⟩

end CVPRelease.Burst

