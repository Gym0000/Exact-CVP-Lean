import ExactCVP.ReleaseBucketDraw
import ExactCVP.ReleaseParityRows
import ExactCVP.ReleaseFlexBucket
import ExactCVP.ReleaseDenseCoeffProgram
import ExactCVP.ReleaseBucketJointTest

/-!
# A uniform draw and its bounded ordered bucket join

* `program_eq` gives the physical placement of the three returning
  texts at offsets 0, 50 and 65. The caller resumes at offset 323.
* `placed` takes the raw calling convention, and `joint` takes the
  same hypotheses bundled as `Input`. Both yield one `Flow.Segment`
  with variable exit ticks. See `Path.resume` for the continuation,
  `Joint.graph` for the joint law and `Joint.tape_law` for the bit order.
* `prefixIn` covers the common prefix through key production. For the
  varying part, `suffix_run` gives `Runs` and each `Tail.exactRun`
  certifies its own `PrefixIn`. `Path.prefix_frame` and `Path.writes_on`
  stop at the branch's return so they never constrain a subsequent caller.
* `fuel` and `charge` have the uniform argument Q, or the actual emitted
  count for a sharper bound. `Paid.rejection` takes that count to zero.
  The unit price uses only the rank and binary widths. The accounting
  window is a proof parameter and does not reserve or clear any memory.
* `metered` takes the full limit in 102. `Paid.continue_dense` proves
  the remaining checks for every interpreter. `Joint.runWith` gives
  the law of the resulting probabilistic search.
-/

namespace CVPRelease.BucketJoint

open LinftySVP.Algorithm (Memory State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open BucketDraw (Sample k len ep xp l r h j out)
open FlexBucket (request selected emitted pairedIDs stable overflow)
open Pilot

open BucketDraw (ticks)
open R.Check (readWords positions readPayload)
open TileRows (hashPairs)

theorem program_eq (pc : ℕ) :
    program pc = BucketDraw.program pc ++
      (ParityRows.parityProgram (pc+50) ++ FlexBucket.program (pc+65)) := by
  change fragment ctl (.seq (lowered BucketDraw.code)
    (.seq (lowered ParityRows.parityText) (lowered R.workText))) pc = _
  rw [LinftySVP.Algorithm.Structured.fragment_seq,
    LinftySVP.Algorithm.Structured.fragment_seq, BucketDraw.code_size, ParityRows.parity_size]
  rfl

variable {n b p Q i : ℕ} {xs : List (Coeff n)} {φ : Sample xs.length n}
    {P : Program} {s z : State}

/-- The payload is the ordered stream of original occurrences, with
two consecutive words per pair. Its content can be read using only
the returned descriptors and the retained signed table. -/
theorem Paid.stream (d : Paid P s b p Q xs φ z i) :
    let K := (hashPairs φ xs).length
    z.mem 213 = (out xs.length n p : ℤ) ∧
    z.mem 214 = (K:ℤ) ∧ z.mem 215 = (if K ≤ Q then 1 else 0) ∧
    overflow z.mem = decide (Q < K) ∧
    readWords z.mem = (decide (K ≤ Q), K, (selected Q φ xs).map positions) ∧
    readPayload xs.get z.mem = (if K ≤ Q then hashPairs φ xs else []) ∧
    LabelMaterial.IdsAt z.mem (z.mem 213).toNat (pairedIDs Q φ xs) ∧
    LabelMaterial.InRange z.mem (z.mem 213).toNat (emitted Q φ xs) xs.length ∧
    List.ofFn (pairedIDs Q φ xs) = (if K ≤ Q then stable φ xs else []) ∧
    Edge.TableAt z.mem b xs.get ∧ Edge.TableAt z.mem (xp xs.length n p)
      (fun r j => xs.get r j % 2 + 1) := by
  have res := d.output.result
  refine ⟨res.answer.1,res.count,res.flag,res.exceeded,res.words,res.values,
    d.output.ids,?_,FlexBucket.pairedIDs_list ..,d.frame.rows,d.output.parity⟩
  rw [res.answer.1, Int.toNat_natCast]
  exact res.valid

/-- At equality all K pairs are emitted. The cursor and header give the
same next free word, including for a zero-length stream. -/
theorem Paid.equality (d : Paid P s b p Q xs φ z i)
    (eq : (hashPairs φ xs).length = Q) :
    z.mem 215 = 1 ∧ overflow z.mem = false ∧
    readWords z.mem = (true,Q,(stable φ xs).map positions) ∧
    z.mem 20 = (next z.mem : ℤ) ∧ next z.mem = pointer z.mem + 2*Q := by
  obtain ⟨_,yes,off,words,_⟩ := d.output.result.equality eq
  refine ⟨yes,off,words,?_,?_⟩
  · rw [d.output.stop]
    exact d.output.cursor eq.le
  · rw [next,d.output.size,emitted,ite_eq_left eq.le,eq]

/-- Every exit lies below the uniform exclusive frontier. The saved
registers include the whole interval 120 through 199. -/
theorem Paid.protection (pos : 0 < xs.length) (d : Paid P s b p Q xs φ z i) :
    next z.mem ≤ p + len xs.length n + xs.length*n + 8*xs.length + 1 +
      2*min (xs.length*xs.length) Q ∧
    (∀ a, 46 ≤ a → a < 200 → z.mem a = s.mem a) ∧
    (∀ a, 256 < a → (a < p ∨ a = pointer z.mem - 1 ∨ next z.mem ≤ a) →
      z.mem a = s.mem a) ∧ SameOutside (writes p Q xs φ) s.mem z.mem := by
  rw [d.output.stop,d.output.base]
  exact ⟨frontier_bound pos (emitted_bound φ),d.frame.saved,d.frame.high,d.frame.outside⟩

/-- One relocated call from signed words. In particular there are no
descriptor, tape, input-width or workspace initialization conditions.
The graph contains the decoded draw and the two-word positions together. -/
theorem placed (pos : 0 < xs.length) (lo : 258 ≤ b) (sep : b + xs.length*n ≤ p)
    (count : s.mem 100 = (xs.length:ℤ)) (rank : s.mem 101 = (n:ℤ))
    (quota : s.mem 102 = (Q:ℤ)) (base : s.mem 103 = (b:ℤ)) (free : s.mem 104 = (p:ℤ))
    (rows : WordsAt s.mem b (xs.flatMap List.ofFn)) (live : s.halted = false)
    (place : At P s.pc (program s.pc)) :
    let u := xs.length
    let D := CVP.Recombination.Draw (Nat.log 2 u) n
    ∃ μ : PMF (Flow.Exit D),
      Joint P s b p Q xs μ ∧ Flow.Segment P s (fuel u n Q) μ ∧
      μ.map Flow.Exit.value = Truncate.uniform D ∧
      μ.map (fun x => observe u n x.state) = (Truncate.uniform D).map (reference p Q xs) ∧
      BucketDraw.CoinSchedule P s (ticks u n) (BucketDraw.setupTicks u + 6) (len u n) ∧
      BucketDraw.StorePlan P s (ticks u n) (BucketDraw.setupTicks u + 8) p (len u n) ∧
      ∀ x ∈ μ.support,
        let a := x.value
        let z := x.state
        let K := (hashPairs a xs).length
        Paid P s b p Q xs a z x.ticks ∧
        z.pc = s.pc+323 ∧ z.halted = false ∧
        x.ticks ≤ fuel u n Q ∧ z.time ≤ s.time + charge p Q P.length xs Q ∧
        BucketDraw.readDesc u n z = a ∧
        z.mem 214 = (K:ℤ) ∧ z.mem 215 = (if K ≤ Q then 1 else 0) ∧
        overflow z.mem = decide (Q < K) ∧
        readWords z.mem = (decide (K ≤ Q), K, (selected Q a xs).map positions) ∧
        LabelMaterial.IdsAt z.mem (z.mem 213).toNat (pairedIDs Q a xs) ∧
        Edge.TableAt z.mem b xs.get ∧ next z.mem ≤ p + len u n + u*n + 8*u + 1 + 2*Q ∧
        (∀ i, 120 ≤ i → i < 200 → z.mem i = s.mem i) ∧
        ∀ i, 256 < i → (i < p ∨ next z.mem ≤ i) → z.mem i = s.mem i := by
  have h : Input b p Q xs s.mem :=
    ⟨pos,lo,sep,⟨count,rank,quota,base,free⟩,ParityRows.raw_iff.mpr rows⟩
  obtain ⟨μ,d⟩ := joint h live place
  have atDraw := (split place).1
  refine ⟨μ,d,d.segment,d.uniform,d.law,
    BucketDraw.coin_schedule h.high pos h.entry live atDraw,
    BucketDraw.single_pass h.high pos h.entry live atDraw,?_⟩
  intro x hx
  have e := d.supported x hx
  have res := e.output.result
  refine ⟨e,e.pc,e.live,e.uniform_bounds.1,e.uniform_bounds.2,e.draw,
    res.count,res.flag,res.exceeded,res.words,e.output.ids,e.frame.rows,
    e.output.next_bound pos,fun i hi hj => e.frame.saved i (by omega) hj,?_⟩
  intro i hi away
  rw [e.output.stop] at away
  exact e.frame.high i hi (away.imp_right Or.inr)

#print axioms BucketDraw.code
#print axioms ParityRows.parityText
#print axioms R.workText
#print axioms suffix
#print axioms code
#print axioms program
#print axioms program_eq
#print axioms program_length
#print axioms suffix_run
#print axioms prefixIn
#print axioms Path.prefix_frame
#print axioms Path.writes_on
#print axioms Path.resume
#print axioms fuel_le
#print axioms charge_le
#print axioms joint
#print axioms Joint.graph
#print axioms Joint.tape_law
#print axioms Joint.runWith
#print axioms metered
#print axioms Paid.stream
#print axioms Paid.protection
#print axioms Paid.rejection
#print axioms Paid.equality
#print axioms Paid.equality_none
#print axioms Paid.rejected_none
#print axioms Paid.required
#print axioms Paid.continue_dense
#print axioms placed
#print axioms Test.singleton
#print axioms Test.negative
#print axioms Test.repeated
#print axioms Test.no_columns

end CVPRelease.BucketJoint
