import ExactCVP.ReleaseCorrection
import ExactCVP.ReleaseEdge
import ExactCVP.ReleaseCorrInitArrays
import ExactCVP.ReleaseCorrInitSigned

/-!
# Initializing a reusable correction workspace

`initText` is a fixed 44-instruction returning fragment. It copies the
input scalars, computes the dependent pointers, backs up registers 18–25
and physically clears the reserved row immediately before the move list.
It uses 8–13 for scratch and 256 for control. It never needs to read an
old score, descriptor, candidate, current coordinate or reserved word.

* `Entry` specifies the eight ports, the placement and just the four
  data arrays. `data_iff` and `from_words` give the flat array interface.
* `init_run`, `init_addressable` and `initialize_workspace` give the compositional,
  host-independent and placed forms. `Installed.contents` gives all
  register, descriptor and input words after initialization or reuse.
* `init_raw` preserves an unspecified current row. `zero_run` physically
  initializes it to zero as well, using a 58-instruction fragment.
* `Installed.update` and `replace_run` support subsequent points. The
  14-instruction writer takes its signed row from the pointer in 108.
* `init_call`, `zero_call` and `replace_call` fall through to the public
  132-instruction correction caller. `run_twice` links two calls.
  Failure leaves a resident point with tag -1 and no accepted result.
* `caller_writes` excludes earlier buffers and the saved descriptors
  throughout the caller. `init_retained` and `replace_retained` cover all
  supported prefixes of the composite runs.
* `exists_entry` witnesses arbitrary prior memory. `empty_test`,
  `zero_budget_test`, `no_columns_test` and `signed_reuse_test` exercise
  the placed programs.
-/

namespace CVPRelease.CorrInit

open LinftySVP.Algorithm (Program State run space WellFormed)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open RSA.RAM.Lib (PrefixIn WordsAt)
open CVP.FixedMoves (correct walk)
open CVP.ResidentFuel (result)
open CVP.ResidentRound (point)

variable {m n : ℕ} {p : Config} {P : Program} {s : State}
  {B : Matrix (Fin m) (Fin n) ℚ} {t : Fin m → ℚ} {c : Fin n → ℤ} {us : List (Fin n → ℤ)}

/-- At any placement, return exactly the call site needed by
`Correction.run_caller`. The step count, cost and frame refer to one
execution. Both old control words can remain arbitrary at this point. -/
theorem initialize_workspace (h : Entry p B t c us s.mem) (live : s.halted = false)
    (place : At P s.pc (initProgram s.pc)) :
    let N := us.length+1
    let dst := p.cp N n
    let E := initWrites p N n
    ∃ z : State,
      run P (8*n+94) s = PMF.pure z ∧ z.pc = s.pc+44 ∧ z.halted = false ∧ WellFormed z ∧
      Correction.Ready B t c us (p.layout N n) p.base dst (p.up n) z.mem ∧
      z.mem 28 = ↑p.cap ∧ p.base+N+9 < (p.layout N n).coeff ∧
      WordsAt z.mem 18 (registerWords p m n N) ∧
      WordsAt z.mem (p.base+N) (descriptorWords p m n N) ∧
      WordsAt z.mem (p.moveBase-n) (moveWords (0::us)) ∧
      PrefixIn initText s.mem (8*n+94) E ∧ SameOutside E s.mem z.mem ∧
      WritePrefix P s (8*n+94) E ∧ Chunks.Follows P s (initLog p m n N) ∧
      PrefixBounds P s (8*n+94) (p.window m).hi ((p.window m).env (s.pc+44)).width ∧
      z.time ≤ s.time + fee (initBits p m s.pc+6) 0 (8*n+94) ∧
      z.peak ≤ max s.peak (space s.mem) + 2*(z.time-s.time) ∧
      ∀ i ≤ 8*n+94, ∀ y ∈ (run P i s).support,
        SameOutside E s.mem y.mem ∧ Protected p m n N s.mem y.mem := by
  intro N dst E
  obtain ⟨z, r⟩ := init_placed h live place
  obtain ⟨regs, saved, moves, _⟩ := r.output.contents
  have time := init_time r
  rw [← (ticks n).1] at time ⊢
  exact ⟨z, r.law, r.pc, r.live, r.well, r.output.ready, r.output.cap, r.output.room,
    regs, saved, moves, r.localWrites, r.frame, r.writes, r.logbook, r.span.prefix, time, r.peak,
    fun i hi y hy => ⟨r.writes.frame i hi y hy, init_protected r hi hy⟩⟩

/-- Initialization and a full invocation observed from the original
entry. The correction fee is charged separately at its relocated PC. -/
theorem initialize_and_call (h : Entry p B t c us s.mem) (live : s.halted = false)
    (place : At P s.pc (initCaller s.pc)) :
    let N := us.length+1
    let dst := p.cp N n
    ∃ k z, run P (initTicks n+k) s = PMF.pure z ∧ z.pc = s.pc+176 ∧ z.halted = false ∧
      WellFormed z ∧ z.mem 28 = ↑p.cap ∧
      z.mem 3 = (if (correct B t us p.cap c).1 = none then -1 else 0) ∧
      result n dst z.mem = (correct B t us p.cap c).1 ∧
      point n dst z.mem = walk B t us c p.cap ∧
      z.mem (p.base+N+8) = ↑(p.cap-(correct B t us p.cap c).2) ∧
      Installed p B t (walk B t us c p.cap) us z.mem ∧
      k ≤ Correction.scans m n N p.cap + 12 ∧
      z.time ≤ s.time + fee (initBits p m s.pc+6) 0 (8*n+94) + callTime p B t c us (s.pc+44) ∧
      z.peak ≤ max s.peak (space s.mem) + 2*(z.time-s.time) ∧
      WritePrefix P s (initTicks n+k) (jointWrites p N n) ∧
      ∀ i ≤ initTicks n+k, ∀ y ∈ (run P i s).support,
        SameOutside (jointWrites p N n) s.mem y.mem ∧ Retained p m n N s.mem y.mem := by
  intro N dst
  obtain ⟨v, k, z, r⟩ := init_call h live place
  have call := r.second.call
  have wr := r.joint h.space.init_sub
  exact ⟨k, z, r.law, r.pc, call.live, call.well, call.permanent, r.tag, r.outcome,
    call.current, call.remaining, r.next, call.steps,
    r.time.trans (Nat.add_le_add_right (Nat.add_le_add_left (init_charge ..) _) _),
    r.peak, wr, fun i hi y hy => ⟨wr.frame _ hi y hy, init_retained r hi hy⟩⟩

#print axioms initText
#print axioms replaceText
#print axioms zeroText
#print axioms initProgram
#print axioms replaceProgram
#print axioms zeroProgram
#print axioms initCaller
#print axioms replaceCaller
#print axioms zeroCaller
#print axioms twice
#print axioms init_run
#print axioms init_addressable
#print axioms initialize_workspace
#print axioms initialize_and_call
#print axioms Installed.update
#print axioms replace_writer
#print axioms zero_run
#print axioms replace_run
#print axioms caller_writes
#print axioms init_retained
#print axioms zero_retained
#print axioms replace_retained
#print axioms run_twice
#print axioms exists_entry
#print axioms empty_test
#print axioms zero_budget_test
#print axioms no_columns_test
#print axioms signed_reuse_test

end CVPRelease.CorrInit
