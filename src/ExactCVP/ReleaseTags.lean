import ExactCVP.ReleaseVectorCall
import ExactCVP.ReleaseTagsCall
import ExactCVP.ReleaseTagsBoundary

/-!
# A charged tag gate for exported vector replies

Place `code pc` at any live host PC. The input registers are 216 (output),
217 (capacity), 220 (bank base), and 224 (export authorization). Only
225 through 235 are written. On success, 225 is one and 226 and 227
describe the tagged tail. The scan leaves the output and 224 intact.

* `run_gate` exposes the physical header, register, prefix and clock contract.
* `run_tags` packages the clean return, and `run_raw` also supports independent
  authorization and a payload unrelated to the guest header.
* `Raw.load_iff`, `Raw.unique_load` and `Raw.exact_scan` give the load schedule
  and the two-sided charge in terms of the widths actually read.
* `Returned.guest_iff`, `Returned.answer` and `Returned.decoder` relate the
  result to stored bits and the tagged interval for subsequent decoding.
* `run_export` includes the preceding copy and erasure. `call` includes
  the external vector invocation, and `svp` carries its success guarantee.

The four straight-line texts use the library's fixed register allocation.
Three actual positive jumps link them using the locally initialized one
in 230. This leaves the caller's control cell 256 untouched.
-/

namespace CVPRelease.Tags

open Guest
open LinftySVP.Algorithm (Program Memory State run bits addressBits space)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

variable {P : Program} {s t : State} {F out pc cap j n : ℕ} {g : Memory}

/-- The variable divisor is nonzero for every signed input, even junk. -/
theorem divisor_ne_zero (z : ℤ) : z + z - 3 ≠ 0 := by omega

/-- A direct characterization using only the authorization and the
physical cells in the input state. Addresses beyond the header's extent
are absent from both this test and the machine's visit list. -/
theorem Raw.resident_iff (r : Raw P F out pc n g s t) :
    t.mem 225 = 1 ↔ s.mem 224 = 1 ∧ 0 < n ∧ s.mem (out+1) = 2 ∧
      ∀ i, 1 ≤ i → i ≤ n → s.mem (out+i) = 1 ∨ s.mem (out+i) = 2 := by
  have cell (i : ℕ) (hi : i < n) : s.mem (out+(i+1)) = g (i+1) := by
    rw [Nat.add_comm i 1, ← Nat.add_assoc, r.buffer.payload i hi]
  rw [r.accept_iff]
  refine and_congr_right fun _ => and_congr_right fun pos => ?_
  rw [show s.mem (out+1) = g 1 from cell 0 pos]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro tags i lo hi
    cases i with
    | zero => omega
    | succ i =>
      rw [cell i hi]
      exact tags i hi
  · intro tags i hi
    rw [← cell i hi]
    exact tags (i+1) (by omega) hi

/-- The returned pointer and length describe the same bits as the guest.
The endpoint can equal F, including when the tail is empty. -/
theorem Returned.decoder (r : Returned P F out pc cap j g s t) (ok : t.mem 225 = 1) :
    ∃ xs, Spec.Stores g (true :: xs) ∧ Ready out t.mem xs ∧
      (t.mem 226).toNat + (t.mem 227).toNat ≤ F ∧
      Pilot.B.Tagged t.mem (t.mem 226).toNat xs := by
  obtain ⟨xs, stored, fits, covered⟩ := r.guest_iff.mp ok
  have ready := r.ready_of_stores stored fits covered
  have room := r.fits
  rw [List.length_cons] at fits
  refine ⟨xs, stored, ready, ?_, ?_⟩
  · rw [ready.ptr, ready.len, Int.toNat_natCast, Int.toNat_natCast]
    omega
  · rw [ready.ptr, Int.toNat_natCast]
    exact ready.tags

/-- Placed gate with the actual output header as the size parameter.
The prefix frame protects even an occupied guest bank. Cleanliness,
when available on entry, is preserved at every observation. -/
theorem run_gate (pl : Placed P s.pc (code s.pc)) (live : s.halted = false)
    (base : s.mem 220 = (F : ℤ)) (dst : s.mem 216 = (out : ℤ))
    (limit : s.mem 217 = (cap : ℤ)) (low : 240 ≤ out) (room : out+1+cap ≤ F)
    (result : Export.Result out cap j g s.mem) :
    let n := (s.mem out).toNat
    ∃ t, Raw P F out s.pc n g s t ∧
      run P (13+10*n) s = PMF.pure t ∧ t.halted = false ∧ t.pc = s.pc+22 ∧
      WritePrefix P s (13+10*n) writes ∧ SameOutside writes s.mem t.mem ∧
      t.time ≤ s.time + (275 * ((1+n) * (1 + addressBits F + addressBits s.pc)) + 6 * space g) ∧
      (t.mem 225 = 0 ∨ t.mem 225 = 1) ∧
      (t.mem 225 = 1 ↔ s.mem 224 = 1 ∧ 0 < n ∧ g 1 = 2 ∧
        ∀ i < n, g (i+1) = 1 ∨ g (i+1) = 2) ∧
      (t.mem 225 = 1 → t.mem 226 = ↑(out+2 : ℕ) ∧ t.mem 227 = ↑(n-1 : ℕ) ∧
        ∃ xs, Ready out t.mem xs) ∧
      ∀ k ≤ 13+10*n, ∀ v ∈ (run P k s).support,
        Preserved F out s.mem v.mem ∧ Export.Result out cap j g v.mem ∧
        v.mem 216 = (out : ℤ) ∧ v.mem 217 = (cap : ℤ) ∧ v.mem 220 = (F : ℤ) ∧
        (Clean F s.mem → Clean F v.mem) := by
  intro n
  have eq : n = count cap j g := by unfold n; rw [result.header, Int.toNat_natCast]; rfl
  have bound := count_le cap j g
  have bit : IsBit (s.mem 224) := by rw [result.status]; split <;> simp [IsBit]
  obtain ⟨t, r⟩ := run_raw (F := F) live rfl pl dst low (by unfold count at bound; omega)
    result.header result.payload bit
  rw [eq, ← steps_eq]
  refine ⟨t, r, r.path.run_eq, r.live, r.stop, r.path.writes, r.saved.same, r.time, r.bit,
    r.accept_iff, ?_, ?_⟩
  · intro ok
    obtain ⟨_, _, _, _, ptr, len⟩ := r.success ok
    exact ⟨ptr, len, r.ready_iff.mp ok⟩
  · intro k hk v hv
    have saved := r.prefix_frame k hk v hv
    exact ⟨saved, saved.result low result, (saved.below _ (by decide)).trans dst,
      (saved.below _ (by decide)).trans limit, (saved.below _ (by decide)).trans base,
      saved.clean⟩

#print axioms code
#print axioms exportCode
#print axioms callCode
#print axioms run_gate
#print axioms Raw.resident_iff
#print axioms Raw.unique_load
#print axioms Returned.trace_space
#print axioms Returned.decoder
#print axioms Returned.answer_of_guest
#print axioms run_export
#print axioms Run.answer
#print axioms call
#print axioms svp

end CVPRelease.Tags
