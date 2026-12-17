import ExactCVP.ReleaseTags
import ExactCVP.ReleaseParse
import ExactCVP.ReleaseDecodeKernel
import ExactCVP.ReleaseDecodeStores
import ExactCVP.ReleaseDecodeBoundary

/-!
# A returning SVP decoder for the physical sparse RAM

Place `code pc G` at the live incoming PC. The first part is the full
`Tags.callCode pc G`. Four instructions then set up `Parse.Dynamic.image`
and five apply the count check. The caller supplies n in 12 and d in 13.
Both stay intact. The acceptance bit is in 2, framing in 9, the number
of committed words in 11 and the next destination in 7.

* `placed_total` needs only execution bounds. It returns one coupled
  segment, the exact guest law and the marginal on optional vectors.
* `svp` uses the public solver assumption. Its success event relates the
  actual integer cells to the same successful shortest-vector sample.
* `Run.accept_iff` characterizes the raw guest reply. `Run.resident_iff`
  uses the copied buffer. Neither requires canonical field encodings.
* `Run.linked` exposes the tag exit and the deterministic suffix on
  the same path. `Returned.runs`, `Returned.accesses`, `Run.failed_gate`
  and `Run.saved` specify its footprint, loads and preserved cells.
* `Run.store_on_path` locates the writing instruction for each committed
  word, including on rejection or when a cell already held that value.
* `Run.asSegment` and `Run.bind_kernel` support continuations. `reply`
  depends on the rank, capacity and raw guest memory alone.

No scratch, output or table cell is assumed zero. Only the guest bank
from the original vector-call contract starts clean. The code never
uses a fixed table address. The price is given by `price_eq`.
-/

namespace CVPRelease.Decode

open Guest CVPRelease.Flow Simulation
open LinftySVP.Algorithm (Program State Memory EveryExecution execute)
open CVPBase.Encoding (Signed pack)
open ShortBits (cap)
open scoped ENNReal

variable {H G : Program} {s : State} {F p out d n T : ℕ} {x : List Bool}
  {ν : PMF (Exit Mark)} {y : Exit Mark}

/-- The words committed so far, including on a truncated input. -/
def committed (d : ℕ) (m : Memory) : List ℤ :=
  List.ofFn fun i : Fin (m 11).toNat => m (d+i.val)

namespace Run

variable (r : Run H G F p out d n s x T ν)
include r

theorem successor (hy : y ∈ ν.support) :
    y.state.pc = s.pc + (code s.pc G).length ∧ y.state.halted = false := by
  rw [code_length]
  exact ⟨(r.valid y hy).next, (r.valid y hy).live⟩

/-- Even the committed prefix of a rejected reply is determined by the
guest. Arbitrary old words after that prefix do not participate. -/
theorem committed_eq (hy : y ∈ ν.support) :
    committed d y.state.mem =
      ((stream (cap x.length) y.value.guest.mem).foldl Parse.Dynamic.push Parse.Dynamic.start).out := by
  obtain ⟨fs, tail, h⟩ := (r.valid y hy).result
  rw [(Parse.Dynamic.scan_result h.parsed.split).1]
  apply List.ext_getElem
  · simp [committed, h.parsed.count]
  · intro i _ hi
    simp only [committed, List.getElem_ofFn]
    exact RSA.RAM.Lib.Compose.wordsAt_get h.parsed.table i hi

/-- The actual register test, including the marker gate. -/
theorem register_iff (hy : y ∈ ν.support) :
    y.state.mem 2 = 1 ↔ y.state.mem 225 = 1 ∧ y.state.mem 9 = 1 ∧ y.state.mem 11 = ↑n := by
  constructor
  · intro ok
    obtain ⟨yes, frame, count, _⟩ := r.accepted hy ok
    exact ⟨yes, frame, count⟩
  · rintro ⟨_, flag, count⟩
    obtain ⟨fs, tail, h⟩ := (r.valid y hy).result
    rw [h.parsed.flag] at flag
    rw [h.parsed.count] at count
    rw [h.flag, ite_eq_left ⟨by split at flag <;> simp_all, by omega⟩]

/-- Transfer the stored-bit predicate across an authorized copy. Only
the header and the declared interval matter, even when the array at d
has changed the rest of the mathematical output view. -/
private theorem stores (hy : y ∈ ν.support)
    (auth : Export.Valid (cap x.length) y.value.journal.length (y.value.guest.mem 0))
    (bs : List Bool) :
    Spec.Stores (Export.view out y.state.mem) bs ↔ Spec.Stores y.value.guest.mem bs := by
  obtain ⟨_, hdr, payload⟩ := (r.valid y hy).copied.good auth
  apply Tags.stores_congr (show Export.view out y.state.mem 0 = y.value.guest.mem 0 from hdr)
  intro i hi
  rw [Export.view_apply, ← Nat.add_assoc, payload i hi]

theorem resident_iff (hy : y ∈ ν.support) :
    y.state.mem 2 = 1 ↔ ∃ fs : List Signed,
      Spec.Stores (Export.view out y.state.mem) (true :: pack fs) ∧ fs.length = n := by
  constructor
  · intro ok
    obtain ⟨fs, saved, _, size⟩ := (r.accept_iff hy).mp ok
    obtain ⟨_, gate, link⟩ := r.linked
    obtain ⟨z, hz, same, _, _, _, suffix, _⟩ := link y hy
    have lo := suffix.source.layout.dst
    have yes := (r.accepted hy ok).1
    rw [suffix.frame 225 (by rw [Parse.Dynamic.mem_domain]; omega)] at yes
    obtain ⟨_, checked⟩ := (gate.valid z hz).gate
    have auth := checked.authorized.mp (checked.toRaw.success yes).1
    rw [← same] at auth
    exact ⟨fs, (r.stores hy auth _).mpr saved, size⟩
  · rintro ⟨fs, saved, size⟩
    have copy := (r.valid y hy).copied
    have len := (Export.tags_of_stores saved).1
    have auth : Export.Valid (cap x.length) y.value.journal.length (y.value.guest.mem 0) := by
      by_contra bad
      have := (copy.bad bad).2
      rw [List.length_cons] at len
      omega
    have fit := Export.copied_le (cap x.length) y.value.journal.length (y.value.guest.mem 0)
    rw [copy.header] at len
    apply (r.reports hy).2.mpr
    exact ⟨fs, (r.stores hy auth _).mp saved, by omega, size⟩

end Run

/-- The successful guest tuple, final table and individual store
occurrences all refer to the same supported physical exit. -/
theorem Run.success_stores {m : ℕ} {A : Spec.Basis m n}
    (r : Run H G F p out d n s (Spec.svpBits A) T ν)
    (ha : LinearIndependent ℚ A.col)
    (sol : Spec.Trial G (Spec.svpBits A) T (fun _ => True)
      (fun u => ∃ z, Spec.Stores u (Spec.answer z) ∧ Spec.Shortest A z)) :
    (2 : ℝ≥0∞)/3 ≤ ν.toOuterMeasure {y | ∃ z,
      Spec.Stores y.value.guest.mem (Spec.answer z) ∧ Spec.Shortest A z ∧
      Written A d y.state.mem z ∧
      ∀ i : Fin n, Stored H s y.ticks (d+i.val) (z i)} := by
  apply (r.success ha sol).trans
  apply ν.toOuterMeasure_mono
  rintro y ⟨⟨z, stored, best, written⟩, hy⟩
  refine ⟨z, stored, best, written, ?_⟩
  intro i
  have cell := (written.2.2.2.2.2 i).1
  exact cell ▸ r.stored hy written.1 i

/-- The total, unbundled interface. The placement and bounds refer to
the one ambient host and its actual incoming live state. -/
theorem placed_total (pl : Placed H s.pc (code s.pc G))
    (vector : VectorCall.Start F p out s x) (lo : 258 ≤ p)
    (pos : 0 < n) (rank : n ≤ x.length)
    (expected : s.mem 12 = ↑n) (dst : s.mem 13 = ↑d)
    (sep : out + 1 + x.length^2 ≤ d) (room : d + x.length^2 ≤ F)
    (bounds : EveryExecution G x (T+1) T T (fun _ => True)) :
    ∃ ν, Run H G F p out d n s x T ν ∧
      Segment H s (ticks x.length T) ν ∧ ν.map result = execute G x (T+1) ∧
      ν.map (fun y => observe n d y.state.mem) = kernel G x T n ∧
      ∀ y ∈ ν.support,
        y.state.pc = s.pc + (code s.pc G).length ∧ y.state.halted = false ∧
        Clean F y.state.mem ∧ Regs F 0 y.state.mem ∧
        Frame F out d (cap x.length) s.mem y.state.mem ∧
        y.state.mem 12 = ↑n ∧ y.state.mem 13 = ↑d ∧
        y.state.time ≤ s.time + price F p s.pc G.length x.length T ∧
        y.state.peak ≤ s.peak + 2 * price F p s.pc G.length x.length T ∧
        Tags.Reports (y.state.mem 2) (Accepts n (cap x.length) y.value.guest.mem) ∧
        observe n d y.state.mem = reply n (cap x.length) y.value.guest.mem := by
  rw [← ShortBits.cap_eq] at sep room
  obtain ⟨ν, r⟩ := total pl (show Start F p out d n s x from
    ⟨vector, lo, pos, rank, expected, dst, sep, room⟩) bounds
  refine ⟨ν, r, r.physical, r.exactLaw, r.replyLaw, ?_⟩
  intro y hy
  have h := r.valid y hy
  exact ⟨(r.successor hy).1, h.live, h.clean, h.regs, h.frame,
    (r.saved hy).1, (r.saved hy).2.1, h.elapsed, h.peak, r.reports hy, r.observed hy⟩

#print axioms Tags.callCode
#print axioms setupOps
#print axioms setup
#print axioms Parse.Dynamic.image
#print axioms Parse.rankText
#print axioms text
#print axioms image
#print axioms entry
#print axioms code
#print axioms image_eq
#print axioms clean
#print axioms code_length
#print axioms placed_code
#print axioms placed_run
#print axioms Returned.runs
#print axioms Returned.accesses
#print axioms Returned.prefix_bounds
#print axioms Run.failed_gate
#print axioms Run.committed_eq
#print axioms Run.register_iff
#print axioms Run.resident_iff
#print axioms Run.accept_iff
#print axioms Run.accepted_widths
#print axioms Run.answer
#print axioms Run.saved
#print axioms Run.store_on_path
#print axioms Run.success_stores
#print axioms Run.jointLaw
#print axioms Run.asSegment
#print axioms Run.bind_kernel
#print axioms price_eq
#print axioms placed_total
#print axioms svp_trial
#print axioms svp

end CVPRelease.Decode
