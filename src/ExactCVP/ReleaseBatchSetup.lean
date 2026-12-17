import ExactCVP.ReleaseIssued
import ExactCVP.ReleaseBatchPick
import ExactCVP.ReleaseBatchSetupStages
import ExactCVP.ReleaseBatchSetupBoundary

/-!
# Physical setup of a projected shortest-vector batch

The 183-instruction image uses only the transpose return and the clean suffix.
The score array follows the zero target. The first square of the coefficient
array is materialized by the identity writer. The remaining rows are reserved
for the runtime batch. Normalized fields and the tagged wire follow those rows.

* `runs` is the placement-independent structured contract.
* `placed` and `Run.stages` give the charged return and each physical interface
  inside it. The three internal breakpoints occur at offsets 33, 158 and 170.
* `execute` exposes the exact boundary with the real batch program. The two
  batch saves are the next instructions in the same host.
* `measured` uses the actual maximum input magnitude width. `projected`
  specializes it to the row-major transpose of a scaled projection table.
* `Run.width`, `Run.all_prices` and `Run.transient` bound local addresses,
  operands and changed values, even if old scratch words are arbitrarily large.
-/
namespace CVPRelease.BatchSetup

open LinftySVP.Algorithm (State Program WellFormed run bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib (PrefixIn)
open Spec (Basis svpBits)
open MatVec (Mat)

variable {x free m r n w : ℕ} {e : ℤ} {X : Mat m r} {Q : Basis m r}
    {s : State} {H S : Program}

/-- All prices, frames, register contents and live continuation refer to the
same run and the same value of the input header. No guest hypothesis is needed. -/
theorem execute (input : Entry x free n e X Q s.mem) (small : Edge.FitsTable w X)
    (live : s.halted = false) (well : WellFormed s)
    (site : At H s.pc (program s.pc ++ BatchPick.program (s.pc+183) S)) :
    let l := (svpBits Q).length
    let pp := p free m r n
    let B := bits e + w + 1
    ∃ u t, Run H s u t x free n w e X Q ∧
      run H t s = PMF.pure u ∧ DenomRAM.Billed H s u t ∧
      t ≤ tickPoly m r B ∧
      u.time ≤ s.time + timePoly free.size s.pc.size m r n B ∧
      u.peak ≤ s.peak + 2 * (u.time-s.time) ∧
      F free m r n l + r ≤ free + spacePoly m r n B ∧
      PrefixIn text s.mem t (writes free m r n l) ∧
      (∀ j ≤ t, ∀ v ∈ (run H j s).support,
        SameOutside (writes free m r n l) s.mem v.mem ∧
        (∀ i, 240 ≤ i ∧ i < 256 ∨ 258 ≤ i ∧ i < free → v.mem i = s.mem i)) ∧
      (∀ j < t, ∀ v ∈ (run H j s).support, s.pc ≤ v.pc ∧ v.pc < s.pc + 183) ∧
      QueryRAM.Encoded (fields free m r n) pp (inputWidth e X) Q u.mem ∧
      Edge.TableAt u.mem (a free m r n) (1 : Mat r r) ∧
      ShortestRAM.Cleared Q X (e : ℚ) ∧
      BatchPick.Start (F free m r n l) pp (Issued.out pp l) (Issued.dst pp l)
        x free (a free m r n) (score free m) w (k n) X Q u ∧
      u.mem 51 = (F free m r n l : ℤ) ∧ u.mem 52 = ((F free m r n l + r : ℕ) : ℤ) ∧
      u.pc = s.pc + 183 ∧ Guest.Placed H u.pc (BatchPick.program u.pc S) ∧
      H[u.pc]? = some (.const 15 0) ∧ H[u.pc+1]? = some (.add 14 228 15) := by
  intro l pp B
  obtain ⟨u,t,h,next⟩ := before_batch input small live well site
  exact ⟨u,t,h,h.physical.law,h.billed,h.fuel,h.polynomial,h.peak,h.frontier,h.pre,
    fun _ hj _ hv => ⟨h.frame_at hj hv,h.preserve hj hv⟩,fun _ hj _ hv => h.inside hj hv,
    h.ready.encoded,h.ready.identity,input.cleared,h.handoff,h.ready.first,h.ready.second,
    h.pc,next,save_site next⟩

/-- The width argument is a proof parameter and need never be stored in memory. -/
theorem measured (input : Entry x free n e X Q s.mem)
    (live : s.halted = false) (well : WellFormed s) (site : At H s.pc (program s.pc)) :
    ∃ u t, Run H s u t x free n (QueryRAM.tableBits X) e X Q :=
  placed input (QueryRAM.tableFits X) live well site

/-- Use the transposed suffix directly, keeping the original n in register 240.
The scale and the independence of the projected columns follow from the
original basis. The transpose itself precedes this fragment. -/
theorem projected {A : Basis m n} {target : Fin m → ℚ} {cut : ℕ}
    (full : LinearIndependent ℚ A.col) (hm : 0 < m) (hc : cut < n)
    (reg : Registers x free m (n-cut) n (GramScale.common A target cut) s.mem)
    (high : 258 ≤ x) (endX : x+m*(n-cut) ≤ free)
    (matrix : Edge.TableAt s.mem x (QueryRAM.suffix A target cut))
    (clean : Guest.Clean free s.mem) (live : s.halted = false) (well : WellFormed s)
    (site : At H s.pc (program s.pc)) :
    let X := QueryRAM.suffix A target cut
    ∃ u t, Run H s u t x free n (QueryRAM.tableBits X) (GramScale.common A target cut)
      X (Projector.image A cut) := by
  obtain ⟨pos,rep⟩ := QueryRAM.suffix_rep target full hc.le
  exact measured ⟨reg,hm,Nat.sub_pos_of_lt hc,Nat.sub_le ..,
    Projector.image_independent A full cut,high,endX,matrix,pos,rep,clean⟩ live well site

#print axioms ShortestRAM.unitsText
#print axioms QueryRAM.wireCode
#print axioms Issued.prologue
#print axioms text
#print axioms program
#print axioms BatchPick.program
#print axioms Entry.cleared
#print axioms Entry.freeHigh
#print axioms Entry.rank_length
#print axioms square_end
#print axioms bank_ge
#print axioms prepare_size
#print axioms size
#print axioms embedded
#print axioms mem_prepare
#print axioms prepare_keeps
#print axioms Registers.prepare
#print axioms mem_finish
#print axioms room
#print axioms wire_keeps
#print axioms Resident.keep
#print axioms prepare_exact
#print axioms wire_runs
#print axioms runs
#print axioms placed
#print axioms Run.pc
#print axioms Run.frame_at
#print axioms Run.resume
#print axioms Run.next
#print axioms ticks_le_price
#print axioms tick_bound
#print axioms capacity_bound
#print axioms size_add
#print axioms address_bound
#print axioms width_le
#print axioms Run.exactPath
#print axioms Run.live
#print axioms memory_bound
#print axioms priced_bound
#print axioms Run.input
#print axioms Run.budget
#print axioms Run.fuel
#print axioms Run.frontier
#print axioms passage
#print axioms no_extra
#print axioms Run.stages
#print axioms Run.preserve
#print axioms Run.inside
#print axioms Run.polynomial
#print axioms Run.width
#print axioms Run.all_prices
#print axioms Run.transient
#print axioms execute
#print axioms measured
#print axioms projected
#print axioms Boundary.single_length
#print axioms Boundary.signed_length
#print axioms Boundary.placed_image
#print axioms Boundary.minimum
#print axioms Boundary.signed

end CVPRelease.BatchSetup
