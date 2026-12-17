import ExactCVP.ReleaseOutStream
import ExactCVP.ReleaseAssembly
import ExactCVP.ReleasePublicCopyZero

/-!
# Physical public writeback and halt

* `copy` is a fixed returning text. `copy_runs` gives its library judgment,
  `code` adds a real halt, and `run_copy` works at any live PC in a host.
  `public_copy` reads the length and message from the source itself.
* The high loop overwrites destinations down through 5. The guarded repair
  of 256 precedes the unrolled low loads. The last load replaces the pointer
  at 0 by the header. Neither the source suffix nor old scratch is inspected.
* `Placed.load_bound`, `Placed.addresses`, `Halted.frame_at` and
  `Halted.well_at` apply at arbitrary observation times. The copy budget
  is at most `timeBound p pc L`, including halt.
* `answerCode` and `failureCode` are separate fixed entries. `writebackCode`
  also supplies a single conditional entry using register 200. Its exact
  execution and shared cost bound are in `run_writeback`.
* `buffered_terminal` and `writeback_terminal` extend a joint law of live
  exits from the original public input. `Joint.observation_mass` identifies
  the physical event of storing a reply in any chosen set.
* `last_is_control`, `long_success`, `one_failure`, `one_success`,
  `zero_exec` and `zero_terminal` exercise the alias and rank boundaries.
-/

namespace CVPRelease.PublicCopy

open LinftySVP.Algorithm (Program State Memory run WellFormed WellFormedBuffer readBits
  loadBits loadBits_bit init)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered.Main (Window)
open RSA.RAM.Lib (PrefixIn)
open CVPRelease.Flow (Segment)

variable {H : Program} {s : State} {p m n b c : ℕ} {v : Memory} {bs : List Bool}

/-- The source premise is precisely the header and the declared tagged words. -/
theorem buffer_iff_source :
    Spec.Stores (OutStream.bufferView p v) bs ↔ Install.Source p bs v := by
  constructor
  · intro h
    have slice := slice_of_stores h
    refine ⟨slice.header, fun i => ?_⟩
    rw [Nat.add_assoc, slice _ (by omega), loadBits_bit]
    rfl
  · intro h
    exact stores_of_words (fun i hi => h.read i hi)

/-- A source-driven interface. The length is read at p, with no separately
supplied list, size, price limit, or clean tail. The live prefix ends just
before the charged halt. All later observations have the same public reply. -/
theorem public_copy (above : 257 < p) (ptr : s.mem 204 = (p : ℤ))
    (valid : WellFormedBuffer (OutStream.bufferView p s.mem)) (sep : (s.mem p).toNat+1 ≤ p)
    (live : s.halted = false) (here : At H s.pc (code s.pc)) :
    let L := (s.mem p).toNat
    let xs := readBits (OutStream.bufferView p s.mem)
    PrefixIn copy s.mem (ticks L) (writes L) ∧
    ∃ z, Placed H s z p xs ∧ z.halted = true ∧ z.pc = s.pc+57 ∧
      (∀ N ≥ ticks L+1, run H N s = PMF.pure z) ∧
      Spec.Stores z.mem xs ∧ (∀ i ≤ L, z.mem i = s.mem (p+i)) ∧
      SameOutside (writes L) s.mem z.mem ∧ z.time ≤ s.time + timeBound p s.pc L ∧
      (WellFormed s → z.peak ≤ s.peak + 2*timeBound p s.pc L) := by
  let xs := readBits (OutStream.bufferView p s.mem)
  have src : Spec.Stores (OutStream.bufferView p s.mem) xs := ⟨valid, rfl⟩
  have len : (s.mem p).toNat = xs.length := Wire.stores_length src
  dsimp only
  rw [len] at sep ⊢
  have h : Layout (window p xs.length) p xs.length := ⟨above, sep, le_rfl⟩
  obtain ⟨_, path, _, _⟩ := copy_path h ptr (slice_of_stores src)
  obtain ⟨z, done⟩ := copy_placed above sep ptr src live here
  exact ⟨path.writes, z, done, done.stopped, done.final_pc, fun _ hN => done.later hN,
    done.stores, done.words, done.frame,
    done.time.trans (Nat.add_le_add_left (budget_poly above sep _) _), fun wf => (done.bounds wf).2⟩

/-- A split budget interface. The caller supplies its own charged live
segment, resident registers on every path, and an allowance for the fixed
conditional writeback. No post-encoding state is an input. -/
theorem charged_writeback {B : Spec.Basis m n} {t : Fin m → ℚ} {μ : PMF (Return n)}
    (start : Segment H (init (loadBits (Spec.cvpBits B t))) (b+1) μ)
    (entry : ∀ x ∈ μ.support, x.state.time ≤ b ∧ x.state.halted = false ∧
      At H x.state.pc (writebackCode x.state.pc) ∧
      ∃ (w : Window) (p : ℕ), Ready w x.state.mem p x.value ∧
        writebackBound w x.state.pc (Assembly.writeback x.value).length ≤ c)
    (good : NearestMass B t μ) :
    ∃ ν, Charged H B t (b+c) writeDuration μ ν := by
  apply writeback_terminal (start.weaken (by omega)) _ good
  intro x hx
  obtain ⟨time, live, here, w, addr, ready, price⟩ := entry x hx
  exact ⟨live, here, w, addr, ready, Nat.add_le_add time
    ((total_poly (y := x.value) (w := w) ready.fits _).trans price)⟩

end CVPRelease.PublicCopy

#print axioms CVPRelease.PublicCopy.copy
#print axioms CVPRelease.PublicCopy.code
#print axioms CVPRelease.PublicCopy.combined
#print axioms CVPRelease.PublicCopy.link
#print axioms CVPRelease.PublicCopy.answerCode
#print axioms CVPRelease.PublicCopy.failureCode
#print axioms CVPRelease.PublicCopy.writebackText
#print axioms CVPRelease.PublicCopy.writebackCode
#print axioms CVPRelease.PublicCopy.zeroProgram
#print axioms CVPRelease.PublicCopy.buffer_iff_source
#print axioms CVPRelease.PublicCopy.copy_runs
#print axioms CVPRelease.PublicCopy.copy_placed
#print axioms CVPRelease.PublicCopy.run_copy
#print axioms CVPRelease.PublicCopy.public_copy
#print axioms CVPRelease.PublicCopy.Placed.load_bound
#print axioms CVPRelease.PublicCopy.Placed.addresses
#print axioms CVPRelease.PublicCopy.Halted.frame_at
#print axioms CVPRelease.PublicCopy.Halted.counters
#print axioms CVPRelease.PublicCopy.Halted.well_at
#print axioms CVPRelease.PublicCopy.budget_poly
#print axioms CVPRelease.PublicCopy.run_answer
#print axioms CVPRelease.PublicCopy.run_failure
#print axioms CVPRelease.PublicCopy.writeback_runs
#print axioms CVPRelease.PublicCopy.run_writeback
#print axioms CVPRelease.PublicCopy.Joint.observation_mass
#print axioms CVPRelease.PublicCopy.buffered_terminal
#print axioms CVPRelease.PublicCopy.writeback_terminal
#print axioms CVPRelease.PublicCopy.charged_writeback
#print axioms CVPRelease.PublicCopy.zero_terminal
