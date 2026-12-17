import ExactCVP.ReleaseWalkState
import ExactCVP.ReleaseTapeRAM
import ExactCVP.ReleaseSetupCounters
import ExactCVP.ReleaseWalkInitAccess
import ExactCVP.ReleaseWalkInitPrices
import ExactCVP.ReleaseWalkInitAdaptive
import ExactCVP.ReleaseWalkInitBoundary
import ExactCVP.ReleaseWalkInitPair

/-!
# A fixed signed walk initializer

* `text` is a single returning RAM fragment. Place `code pc` at any pc
  with any continuation. Its 82 instructions include the full counter
  and multiplier images. There is no input-dependent code.
* `Input` is the resident ABI. `signed_segment` gives the exact joint law,
  a prefix certificate, all access and resource bounds, and the signed
  first query. `Return.registers` projects the register contract.
* `Run.library` connects the deterministic library certificates to the
  charged phases of the run. `Run.all_prefix` preserves the input at
  every intermediate state. `Run.tape_joint` relates the retained tape
  to register 215. `Run.resume` resumes with the actual counters.
* `signed_prices` gives the polynomial at every placement. `time_le_bank`
  has a uniform coefficient if F bounds both the wire and the image end.
  `address_charge` records why the general bound includes address widths.
* `initial` feeds the existing signed site. `initial_reserved` includes
  the write allowance when constructing a site. Both use `signed_node`.
* `Boundary.ticket` and `Pair.run_pair` exercise adjacent layouts in both
  orders. `Boundary.site_initial` instantiates the adaptive interface.
-/

namespace CVPRelease.WalkInit

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.LinkedBounds
open LinftySVP.Layered (block)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open TapeRAM (Ticket)

variable {N base dst tape p F : ℕ} {s z : State} {H : Program}

/-- The setup certificate and the one-instruction suffix certificates
on the actual states reached by the multiplier. Each suffix has the
same final memory as the corresponding branch of the joint PMF. -/
theorem Run.library {x : Block N} {ret : Ticket (Walk.multiplierBits N (height x)) → State}
    (e : Run H s x base dst tape p F ret) :
    let h := height x
    let w := window N h p F
    Runs w prepare s.mem (prepareTicks h) prepareWrites (fun u => Staged u N h tape p) ∧
    ∃ v mid draw, Phases w H s N h tape p v mid draw ret ∧
      ∀ r, Runs w (block saveOps) (draw r).mem 1 {215}
        (fun u => u = (ret r).mem ∧ Post u x base dst tape p F r) := by
  obtain ⟨v, mid, draw, path⟩ := e.path
  have high := e.input.tapeHigh
  have top : 257 < F := high.trans ((Nat.le_add_right ..).trans e.input.fits)
  have b := room N (height x) p top
  have pos : 0 < height x := Nat.succ_pos _
  refine ⟨prepare_runs b pos e.input.toArgs, v, mid, draw, path, ?_⟩
  intro r
  have kept := path.staged.frame high
    (frame_mono (path.multiplier.call.frame (TapeRAM.numberLaw_mem r)) Finset.subset_union_left)
  have copy := save_runs b pos kept r (path.multiplier.register r).1
  apply copy.result
  intro u fr word
  have endFrame : SameOutside {215} (draw r).mem (ret r).mem :=
    (path.copyWrites r).frame 1 le_rfl _ (by rw [(path.copy r).run]; simp)
  have eq : u = (ret r).mem := by
    apply Finsupp.ext
    intro i
    by_cases hit : i = 215
    · subst i
      exact word.trans (path.copied r).symm
    · have outside : i ∉ ({215} : Finset ℕ) := by simpa using hit
      exact (fr i outside).trans (endFrame i outside).symm
  exact ⟨eq, eq.symm ▸ (e.returned r).post⟩

/-- Direct projections of the physical first node, useful without a site. -/
theorem Return.registers {x : Block N} {r : Ticket (Walk.multiplierBits N (height x))}
    (done : Return s z x base dst tape p F r) :
    let h := height x
    let P := padSize N h
    z.pc = s.pc + (code s.pc).length ∧ z.halted = false ∧
    WalkState.Fixed z.mem N P base dst h r.val ∧ (WalkState.State.initial h).At h P z.mem ∧
    BlockABI.Request z.mem N P base dst (2^(h+3)) r.val (h-1) 0 0 ∧
    z.mem 218 = (Vote.repetitions (Signed.precision h) : ℤ) ∧ z.mem 219 = (p : ℤ) ∧
    z.mem 204 = (p : ℤ) ∧ z.mem 220 = (F : ℤ) ∧ Guest.Clean F z.mem ∧
    BlockABI.Encoded z.mem base x ∧ SameOutside (writes tape N h) s.mem z.mem := by
  have b := done.post
  exact ⟨by rw [code_length, done.pc], done.live, b.fixed, b.cursor, b.request, b.rounds,
    b.wire, b.input.header, b.input.bank, b.input.clean, b.input.encoded, done.same⟩

/-- One segment from the resident signed encoding up to the next instruction.
The joint PMF is observed from the actual run. The same return function
witnesses the physical law for every multiplier in the uniform support. -/
theorem signed_segment (hN : 0 < N) (A B C : Edge N)
    (a : Input s.mem (encode A B C) base dst tape p F)
    (live : s.halted = false) (placed : At H s.pc (code s.pc)) :
    let x := encode A B C
    let h := height x
    let P := padSize N h
    let L := Walk.multiplierBits N h
    let k := ticks N h
    let ρ := law H s N h
    PrefixIn text s.mem k (writes tape N h) ∧
    TapeRAM.Accesses H s k (reads tape N h) (writes tape N h) ∧
    Resources H s N h tape p F ∧
    Flow.Segment H s k ρ ∧ ρ.map Flow.Exit.value = Walk.uniform (Nat.two_pow_pos L) ∧
    (∃ ret, Run H s x base dst tape p F ret ∧
      ρ = TapeRAM.exits (Walk.uniform (Nat.two_pow_pos L)) ret k ∧
      ∀ r, Return s (ret r) x base dst tape p F r) ∧
    ∀ y ∈ ρ.support, y.ticks = k ∧ Return s y.state x base dst tape p F y.value ∧
      (Walk.signedTrial hN A B C).plan y.value =
        .call (WalkState.requested hN P y.state.mem)
          (fun b => ((WalkState.State.initial h).step b).tree hN x P h y.value.val) := by
  dsimp only
  obtain ⟨ret, e⟩ := execute a live placed
  refine ⟨input_prefixIn a, e.access, e.resources, e.segment, e.marginal,
    ⟨ret, e, e.joint, e.returned⟩, ?_⟩
  intro y hy
  obtain ⟨eq, done⟩ := e.valid (y := y) hy
  exact ⟨eq, done, done.first_plan hN⟩

/-- For a fixed PC and header the tick bound is linear and the time and
additive space bounds are cubic in h + log2 P + log2 F + 1. For variable
addresses the second bound is uniform in their common address ceiling. -/
theorem signed_prices (A B C : Edge N)
    (a : Input s.mem (encode A B C) base dst tape p F)
    (live : s.halted = false) (placed : At H s.pc (code s.pc)) :
    let h := height (encode A B C)
    let P := padSize N h
    let n := sizeParam h P F
    let K := coefficient p s.pc
    let k := ticks N h
    let cap := charge N h p F s.pc
    cap.fits ⟨200*n, K*n^3⟩ ∧
    TapeRAM.PrefixSafe H s k (K*n^3) (writes tape N h) ∧
    ∀ U, F ≤ U → p ≤ U → s.pc + 82 ≤ U →
      let b := sizeParam h P U
      cap.fits ⟨200*b, 40000*b^3⟩ ∧ PrefixBounds H s k F (13*b) ∧
      TapeRAM.PrefixSafe H s k (40000*b^3) (writes tape N h) := by
  obtain ⟨_, e⟩ := execute a live placed
  refine ⟨e.resources.fixed.1, e.resources.fixed.2, ?_⟩
  intro U hf hp hc
  obtain ⟨fuel, price, rest⟩ := e.resources.polynomial hf hp hc
  exact ⟨⟨fuel, price⟩, rest⟩

#print axioms loadOps
#print axioms controlOps
#print axioms clearOps
#print axioms saveOps
#print axioms prepare
#print axioms text
#print axioms code
#print axioms read
#print axioms prepare_runs
#print axioms save_runs
#print axioms prefixIn
#print axioms Run.library
#print axioms Return.registers
#print axioms signed_segment
#print axioms signed_prices
#print axioms initial
#print axioms initial_reserved
#print axioms execute_signed

end CVPRelease.WalkInit
