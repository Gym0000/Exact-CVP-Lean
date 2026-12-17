import ExactCVP.ReleaseCorrBatchBounds

/-! # Composition on a single host, retaining time, accesses and prefix writes -/

namespace CVPRelease.CorrBatch

open LinftySVP.Algorithm (Program State Memory run bits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment testState)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)

variable {m n : ℕ} {d : Params m n} {P : Program} {s y z : State}
    {k j K J T U : ℕ} {E F : Finset ℕ}

/-- All observations refer to the same deterministic interval of the host. -/
structure Segment (d : Params m n) (P : Program) (s z : State) (k K T : ℕ)
    (E : Finset ℕ) : Prop where
  law : run P k s = PMF.pure z
  live : z.halted = false
  steps : k ≤ K
  time : z.time ≤ s.time + T
  writes : WritePrefix P s k E
  access : AtSteps P k s (Correction.Access d.cells d.operandBound)

namespace Segment

theorem frame (r : Segment d P s z k K T E) : SameOutside E s.mem z.mem :=
  r.writes.frame k le_rfl z (by rw [r.law]; simp)

theorem addresses (r : Segment d P s z k K T E) :
    PrefixBounds P s k d.cells d.operandBound :=
  Correction.prefix_of_access r.access

theorem resume (r : Segment d P s z k K T E) (a : ℕ) :
    run P (k+a) s = run P a z := Input.continue_run r.law a

theorem enlarge (r : Segment d P s z k K T E) (sub : E ⊆ F) :
    Segment d P s z k K T F := { r with writes := writePrefix_mono r.writes sub }

theorem join (r : Segment d P s y k K T E) (v : Segment d P y z j J U E) :
    Segment d P s z (k+j) (K+J) (T+U) E := by
  exact ⟨(r.resume j).trans v.law, v.live, Nat.add_le_add r.steps v.steps,
    v.time.trans (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right r.time _),
    writePrefix_append r.law r.writes v.writes, Correction.append_access r.law r.access v.access⟩

theorem of_span (span : Span d.window d.limit P s z k) (live : z.halted = false)
    (wr : WritePrefix P s k E) (len : k ≤ K) (short : K ≤ 8*n+14) :
    Segment d P s z k K (d.unit*K) E := by
  have paid := span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left d.unit len) _)
  exact ⟨span.run, live, len, paid, wr, Correction.paid_access span.run span.prefix
    (paid.trans (Nat.add_le_add_left
      ((Nat.mul_le_mul_left d.unit short).trans (le_max_right ..)) _))⟩

/-- A conditional or unconditional relative transfer in the linked code.
The charged instruction includes the absolute destination. -/
theorem jump {r target : ℕ} (live : s.halted = false)
    (fetch : P[s.pc]? = some (.jmpPos r target)) (bound : target ≤ d.limit)
    (reg : r < d.window.hi) (wide : bits (s.mem r) ≤ (d.window.env 0).width) :
    Segment d P s (testState r target s) 1 1 d.unit E := by
  have span := Steps.testSpan live fetch bound reg wide
  have wr : WritePrefix P s 1 E := by
    intro a ha u hu _ i get b hit
    obtain rfl := Nat.lt_one_iff.mp ha
    have eq : u = s := (PMF.mem_support_pure_iff _ _).mp hu
    subst u
    obtain rfl : i = .jmpPos r target := Option.some.inj (get.symm.trans fetch)
    cases hit
  simpa only [Nat.mul_one] using of_span (d := d) span rfl wr le_rfl (by omega)

end Segment

/-- The retained library certificate for a placed Text. In particular its
prefix is valid on every host at which this text is placed. -/
structure Placed (d : Params m n) (P : Program) (s z : State) (k K : ℕ)
    (text : Text) (E : Finset ℕ) : Prop extends Segment d P s z k K (d.unit*K) E where
  code : At P s.pc (fragment ctl (lowered text) s.pc)
  pc : z.pc = s.pc+(lowered text).size
  path : Steps d.window text s.mem z.mem k
  localWrites : PrefixIn text s.mem k E
  span : Span d.window d.limit P s z k

theorem place_text {text : Text} {post : Memory → Prop}
    (live : s.halted = false) (atText : At P s.pc (fragment ctl (lowered text) s.pc))
    (limit : s.pc+(lowered text).size ≤ d.limit)
    (r : Runs d.window text s.mem K E post) (short : K ≤ 8*n+14) :
    ∃ k z, Placed d P s z k K text E ∧ post z.mem := by
  obtain ⟨u, k, steps, len, value, _, pre⟩ := r
  obtain ⟨z, data, pc, running, hosts⟩ := steps s rfl
  have span := hosts P live atText d.limit limit
  subst u
  exact ⟨k, z, ⟨Segment.of_span span (running live) (pre P s rfl live atText) len short,
    atText, pc, steps, pre, span⟩, value⟩

end CVPRelease.CorrBatch
#print axioms CVPRelease.CorrBatch.Segment.join
#print axioms CVPRelease.CorrBatch.Segment.jump
#print axioms CVPRelease.CorrBatch.place_text
