import ExactCVP.ReleaseExitFields
import ExactCVP.ReleaseMatVec
import ExactCVP.ReleaseTransportClock
import ExactCVP.ReleaseTransportRanks

/-!
# Common transport from reduced coordinates to the public exit

Both selection branches enter the same 54-instruction fragment. The entry
words at 240, 242, 245, 202 and 204 are rank, original length, change base,
candidate base and destination. `Entry.of_words` accepts flat signed arrays.
`Entry.of_memory` instead reads their mathematical values from memory.

* `runs` is the returning library contract and `trace` gives the exact
  instruction count together with the complete indirect access schedule.
* `transport` exposes the live exit, real charge, sparse peak and write
  frame in any host. `transport_words` takes individual wire premises.
* `Return.follows`, `Return.load_at`, `Return.store_at` and
  `Return.no_gap_access` describe the actual supported prefixes.
* `Return.clock` identifies the sum of actual instruction charges and the
  maximum sparse space along the unique execution.
* `overhead_rate`, `fieldBound_rate` and `rates` give uniform rate bounds.
* `Boundary.empty`, `Boundary.signed` and `Boundary.both_regimes` exercise
  the same placed program with dirty memory and a live continuation.

The next instruction is available to the public writer. This fragment never
addresses the scratch buffer whose base it constructs.
-/

namespace CVPRelease.Transport

open LinftySVP.Algorithm (Program State run space WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib (WordsAt zm PrefixIn)
open Spec (Coeff)

variable {n L w base src dst : ℕ} {U : Tiny.Change n} {z : Coeff n}
  {H : Program} {s t : State}

/-- Closed formula for the physically computed pointer. -/
theorem pointer_eq (L dst n : ℕ) : pointer L dst n = dst+n+(L+256)^1024 := by
  rw [pointer, power_eq, show (2 : ℕ)^10 = 1024 by decide]

theorem fieldBound_eq (L d : ℕ) : fieldBound L d = d + 1024 * (L.size + 10) + 2 := by
  rw [fieldBound, powerBits_eq]

theorem fieldBound_le (L d : ℕ) : fieldBound L d ≤ d + 1024 * (L+10) + 2 :=
  Nat.add_le_add_right (Nat.add_le_add_left (powerBits_le L) d) 2

theorem overhead_eq (L w d c : ℕ) :
    let a := d+c+7
    overhead L w d c = (1 + 3*a + (3*w + 1024*(L+10) + a + 3)^2) * (31 + L*(10*L+15)) := rfl

/-- The same allowance covers the charged clock and the observation fuel.
The value in the exit is the unscaled integer image, including its sign. -/
theorem Return.charged_segment (r : Return H s t L w base src dst U z) :
    Flow.Segment H s (overhead L w dst.size s.pc.size)
      (PMF.pure (Flow.Exit.mk (Tiny.push U z) t (ticks n))) ∧
    t.time ≤ s.time + overhead L w dst.size s.pc.size ∧
    ExitFields.Row L (fieldBound L dst.size) ⟨Tiny.push U z, t, ticks n⟩ :=
  ⟨r.segment.weaken (ticks_le r.entry.rank_le ..), r.time_bound, r.row⟩

/-- Main placed contract. The endpoint and the deterministic run witness
are shared by the descriptor, frame, clock and peak conclusions. -/
theorem transport (h : Entry L w base src dst U z s.mem)
    (live : s.halted = false) (here : At H s.pc (program s.pc)) :
    ∃ t, Return H s t L w base src dst U z ∧
      run H (ticks n) s = PMF.pure t ∧ t.pc = s.pc+54 ∧ t.halted = false ∧
      Output L dst (Tiny.push U z) t.mem ∧
      ExitFields.Row L (fieldBound L dst.size) ⟨Tiny.push U z, t, ticks n⟩ ∧
      PrefixIn text s.mem (ticks n) (writes dst n) ∧
      WritePrefix H s (ticks n) (writes dst n) ∧
      (∀ j ≤ ticks n, ∀ v ∈ (run H j s).support, SameOutside (writes dst n) s.mem v.mem) ∧
      t.time ≤ s.time + overhead L w dst.size s.pc.size ∧ WellFormed t ∧
      t.peak ≤ max s.peak (space s.mem) + 2 * overhead L w dst.size s.pc.size ∧
      (WellFormed s → t.peak ≤ s.peak + 2 * overhead L w dst.size s.pc.size) := by
  obtain ⟨t, r⟩ := placed h live here
  exact ⟨t, r, r.run_eq, r.pc, r.live, r.out, r.row, r.localWrites, r.targets,
    fun _ hj _ hv => r.frame_at hj hv, r.time_bound, r.well, r.peak, r.peak_bound⟩

/-- Direct caller interface. Both input ends may meet the destination
exactly. The only placement assumption concerns the fragment in the host. -/
theorem transport_words
    (rank : s.mem 240 = (n : ℤ)) (wire : s.mem 242 = (L : ℤ))
    (mat : s.mem 245 = (base : ℤ)) (vec : s.mem 202 = (src : ℤ))
    (dest : s.mem 204 = (dst : ℤ)) (hn : n ≤ L) (hb : 258 ≤ base) (hs : 258 ≤ src)
    (he : base+n*n ≤ dst) (hv : src+n ≤ dst)
    (data : WordsAt s.mem base (zm U)) (candidate : WordsAt s.mem src (List.ofFn z))
    (hu : Edge.FitsTable w U) (hz : Edge.Fits w z)
    (live : s.halted = false) (here : At H s.pc (program s.pc)) :
    ∃ t, Return H s t L w base src dst U z ∧
      run H (ticks n) s = PMF.pure t ∧ t.pc = s.pc+54 ∧ t.halted = false ∧
      WordsAt t.mem dst (List.ofFn (Tiny.push U z)) ∧
      t.mem 200 = 1 ∧ t.mem 202 = (dst : ℤ) ∧ t.mem 203 = (n : ℤ) ∧
      t.mem 204 = (pointer L dst n : ℤ) ∧
      dst+n ≤ pointer L dst n ∧ ResultBits.reply L + 1 ≤ pointer L dst n ∧
      (pointer L dst n).size ≤ fieldBound L dst.size ∧
      ExitFields.Row L (fieldBound L dst.size) ⟨Tiny.push U z, t, ticks n⟩ ∧
      SameOutside (writes dst n) s.mem t.mem ∧
      t.time ≤ s.time + overhead L w dst.size s.pc.size ∧
      t.peak ≤ max s.peak (space s.mem) + 2 * overhead L w dst.size s.pc.size := by
  have entry := Entry.of_words rank wire mat vec dest hn hb hs he hv data candidate hu hz
  obtain ⟨t, r⟩ := placed (s := s) entry live here
  exact ⟨t, r, r.run_eq, r.pc, r.live, r.out.words, r.out.flag, r.out.vector,
    r.out.rank, r.out.scratch, (pointer_room ..).1, (pointer_room ..).2, pointer_size hn dst,
    r.row, r.frame, r.time_bound, r.peak⟩

#print axioms text
#print axioms program
#print axioms ticks
#print axioms pointer
#print axioms fieldBound
#print axioms overhead
#print axioms clean
#print axioms no_halt
#print axioms program_length
#print axioms placement
#print axioms pointer_eq
#print axioms fieldBound_eq
#print axioms fieldBound_le
#print axioms overhead_eq
#print axioms reply_bound
#print axioms runs
#print axioms prefixIn
#print axioms placed
#print axioms Return.clock
#print axioms Return.no_gap_access
#print axioms Return.charged_segment
#print axioms transport
#print axioms transport_words
#print axioms rates
#print axioms Boundary.empty
#print axioms Boundary.signed
#print axioms Boundary.both_regimes

end CVPRelease.Transport
