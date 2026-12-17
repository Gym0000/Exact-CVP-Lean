import ExactCVP.ReleaseDirectPick
import ExactCVP.ReleaseForestRun
import ExactCVP.ReleaseListFuel
import ExactCVP.ReleaseTransfers
import ExactCVP.ReleaseSpill
import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseRootReturnBoundary
import ExactCVP.ReleaseRootReturnCost
import ExactCVP.ReleaseRootReturnStride

/-!
# Returning the original-rank forest to the list consumer

* `save` and `reload` each consist of 46 fixed instructions. The only
  temporary is 20. The exact write sets are in `mem_save` and `mem_load`.
  `install` advances 113 by 14 and publishes the descriptor in 148.
* `of_ready` and `prepare` recover the physical ListFuel.Start. Register
  126 is arbitrary. `Prepared.reads` gives the final three instruction
  fetches and both real operands. `Paid.store` and `Paid.load` describe
  the indirect accesses, one for each word of `Data.words`.
* `hot_of_ready` returns the ordered list, and `cold_of_ready` includes
  the paid picker. `Cold.list` recovers the very same intermediate exit.
  The images are chosen by the caller.
* `after_hot` and `after_cold` accept a paid forest stage. `full_hot`
  and `full_cold` also include the initial save and ForestLoop.launch.
  The one-tree contract is `Tree`. No bound on the concatenation is an
  input. `uniform` and `elapsed` bound the adapter prices alone.
* `Test.linked_empty`, `Test.signed` and `Test.zero_stride` exercise
  the two placements, signed data, dirty registers and degenerate rows.
-/
namespace CVPRelease.RootReturn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Local Stage)
open Spec (Basis Coeff)
open ScoreRAM (clearedX clearedV)
open CVPBase.Distance (denominator)
open ForestLoop (Batch Ready AtPC cursor)
open CVPRelease.Flow (Exit)

variable {m n H B F : ℕ} {D : Data m n} {raw : List (Coeff n)}
    {P : Program} {s z u : State} {v a : Memory}
variable {t : Batch} {C : Data m t.n} {k : ℕ} {xs : List t.Row} {l e : State}

/-- Library semantics, actual clock, and exact memory effects of saving
on the caller's run. The low bank, including the argument to ForestArgs,
can be inspected at every prefix via Paid.save_prefix. -/
theorem Installed.contract (h : Installed D H P s z) :
    Runs (window H D.width) saveText s.mem 46 (saveWrites H)
      (fun r => r = z.mem ∧ Stored D H r ∧ r 113 = ((H+14:ℕ):ℤ) ∧ Guest.Clean (H+14) r) ∧
    PrefixIn saveText s.mem 46 (saveWrites H) ∧ SameOutside (saveWrites H) s.mem z.mem ∧
    run P 46 s = PMF.pure z ∧ z.pc = s.pc+46 ∧ z.halted = false ∧
    z.time = s.time + Clear.blockCharge saveOps s.mem ∧
    z.time ≤ s.time + fee H D.width ∧ z.mem 257 = s.mem 257 := by
  obtain ⟨lib,pre,fr⟩ := h.paid.library
  refine ⟨lib.result ?_,pre,fr,h.paid.path.run_eq,h.paid.next,h.paid.path.live,
    h.paid.path.time,h.paid.time,h.high.gap h.entry.inputs.high⟩
  rintro _ _ rfl
  exact ⟨rfl,h.stored,h.free,h.clean⟩

/-- Exact library contract for the reload and the three independent
copies. The ordered table, live state and clean tail are in Start. -/
theorem Prepared.contract (h : Prepared D H B F raw P s z) :
    let w := D.loadWidth B raw.length F
    Runs (window H w) loadText s.mem 46 loadWrites
      (fun r => r = z.mem ∧ D.Start B F raw {z with mem := r} ∧
        r 127 = s.mem 118 ∧ r 128 = s.mem 117 ∧ r 129 = s.mem 113 ∧ r 126 = s.mem 126) ∧
    PrefixIn loadText s.mem 46 loadWrites ∧ SameOutside loadWrites s.mem z.mem ∧
    run P 46 s = PMF.pure z ∧ z.pc = s.pc+46 ∧ z.halted = false ∧
    z.time = s.time + Clear.blockCharge loadOps s.mem ∧ z.time ≤ s.time + fee H w ∧
    AppendRoots.readback n s.mem = raw ∧ Kept F s.mem z.mem := by
  intro w
  obtain ⟨lib,pre,fr⟩ := h.paid.library
  refine ⟨lib.result ?_,pre,fr,h.paid.path.run_eq,h.paid.next,h.paid.path.live,
    h.paid.path.time,h.paid.time,h.back.read,h.frame⟩
  rintro _ _ rfl
  exact ⟨rfl,h.start,h.copied.1,h.copied.2.1,h.copied.2.2,h.dirty⟩

/-- All picker writes are accounted for from the actual hot return,
including its five-instruction instance refresh. -/
theorem Cold.suffix (h : Cold D H B F raw P s u l e z) :
    let site := D.site B F raw
    let out := D.out raw
    let E := DirectPick.suffixWrites site out.length n
    let j := 5 + DirectPick.ticks out.length m n
    run P j l = PMF.pure z ∧ z.pc = l.pc+150 ∧
    Runs (DirectPick.window site out.length m n (D.digits B F raw)) DirectPick.suffix
      l.mem j E (fun v => v = z.mem ∧ DirectPick.Result site D.A D.t out v) ∧
    PrefixIn DirectPick.suffix l.mem j E ∧ SameOutside E l.mem z.mem := by
  obtain ⟨law,pc,lib,pre,fr,_⟩ := h.chain.suffix_run
    (DirectPick.ready h.adapter.start h.chain.original h.chain.returnedList).src
  exact ⟨law,pc,lib,pre,fr⟩

/-- At the final forest cursor, without an external row bound, the
caller obtains the exact physical ports for the hot continuation. -/
theorem hot_of_ready (old : Stored C H v) (base : H+14 ≤ t.base)
    (r : Ready t v k 0 xs s) (pl : Guest.Placed P s.pc (hot s.pc)) :
    let site := C.site t.base (cursor s) xs
    let out := C.out xs
    ∃ u z, Hot C H t.base (cursor s) xs P s u z ∧
      Local P s z (C.hotCost t.base (cursor s) xs H s.pc) ∧
      z.pc = s.pc+836 ∧ AppendRoots.readback t.n s.mem = xs ∧
      z.mem 41 = (out.length:ℤ) ∧ z.mem 218 = (site.rows:ℤ) ∧ z.mem 248 = (site.free:ℤ) ∧
      Edge.TableAt z.mem site.rows out.get ∧ TrimRAM.readRows t.n z.mem = out ∧
      Guest.Clean site.free z.mem ∧ Kept H v z.mem ∧ z.mem 257 = v 257 := by
  obtain ⟨u,z,h⟩ := hot_execute (of_ready old base r) pl
  have frame := final_frame base r h.high
  exact ⟨u,z,h,h.paid,h.pc,r.control.read,h.result.count,h.result.source,h.result.free,
    h.result.rows,h.result.decoded,h.result.tail,frame,frame.gap old.inputs.high⟩

/-- The optional cold caller preserves the list data, refreshes its
instance bank and copies the chosen row. Empty output gives a zero row. -/
theorem cold_of_ready (old : Stored C H v) (base : H+14 ≤ t.base)
    (r : Ready t v k 0 xs s) (pl : Guest.Placed P s.pc (cold s.pc)) :
    ∃ u l e z, Cold C H t.base (cursor s) xs P s u l e z ∧
      Local P s z (C.coldCost t.base (cursor s) xs H s.pc) ∧ z.pc = s.pc+986 ∧
      TrimRAM.readRows t.n l.mem = C.out xs ∧ z.mem 215 = l.mem 41 ∧
      Edge.RowAt z.mem (z.mem 217).toNat (C.answer xs) ∧
      Guest.Clean (z.mem 225).toNat z.mem ∧ Kept H v z.mem ∧ z.mem 257 = v 257 ∧
      ((C.out xs).length = 0 → Edge.RowAt z.mem (z.mem 217).toNat (0 : t.Row)) := by
  obtain ⟨u,l,e,z,h⟩ := cold_execute (of_ready old base r) pl
  have frame := final_frame base r h.high
  have phys := h.physical
  rw [r.control.read] at phys
  obtain ⟨_,count,_,_,row,_,clean,_,empty⟩ := phys
  exact ⟨u,l,e,z,h,h.paid,h.pc,h.list.result.decoded,count,row,clean,frame,
    frame.gap old.inputs.high,empty⟩

#print axioms saveText
#print axioms loadText
#print axioms save
#print axioms reload
#print axioms hot
#print axioms cold
#print axioms forestHot
#print axioms forestCold
#print axioms install
#print axioms Installed.contract
#print axioms of_ready
#print axioms prepare
#print axioms Prepared.contract
#print axioms Prepared.reads
#print axioms Cold.suffix
#print axioms hot_of_ready
#print axioms cold_of_ready
#print axioms after_hot
#print axioms after_cold
#print axioms full_hot
#print axioms full_cold
#print axioms uniform
#print axioms elapsed
#print axioms Test.linked_empty
#print axioms Test.signed
#print axioms Test.zero_stride

end CVPRelease.RootReturn
