import ExactCVP.ReleaseMoveInit
import ExactCVP.ReleaseIssuedClip
import ExactCVP.ReleaseMoveOneClient

/-!
# One complete weak movement draw

Place `code pc S` in any caller. Its successive offsets are 0 for the
336 instructions of MoveInit, 336 for the 19 direct adapter instructions,
and 355 for IssuedClip.dispatchProgram. Its length is 821 + 16 * S.length.

* `complete` starts from the raw registers, resident matrix and free base.
  The tape, plan and optional reply are sampled inside this image.
* `Run.joint` reads the tape, plan, optional parser result and clipped row
  together. `Run.answer` and `Run.bufferLaw` give the external service law.
  `Run.compare` uses the same guest state for the Weak.draw comparison.
  `Run.weak_eq` states the additional decoder agreement for exact replacement.
  `Run.rank_bound` uses the physical service directly.
* `Run.result`, `Run.classified` and `Run.bill` hold on every supported exit.
  `Run.repeatable` includes an optional 13-instruction reset after the image.
  `Run.cursor`, `limit_eq` and `growth` bound the clean next address.
* `Boundary.empty` needs no assumption on the guest. `Boundary.active` and
  `Boundary.padding` use particular tapes in the support of the full run.
-/

namespace CVPRelease.MoveOne

open LinftySVP.Algorithm (Program State WellFormed run space)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff)
open MatVec (Mat)
open CVPRelease.Flow (Exit Segment)
open CVP.Parameters (Cost)
open scoped ENNReal

variable {m n P b o h u : ℕ} {e : ℤ} {X : Mat m n} {A : Basis m n}
  {H S : Program} {s : State} {ρ : ℝ} {τ : Cost} {ν : PMF (Exit (Coeff n))}

/-- The sample read at the end is exactly the tape of the earlier live
planner return. At dispatch the two flags, signed factor and matrix are
still available, and the query and clipping arguments are installed. -/
theorem Run.handoff (g : Run H S s P b o u h e X A τ ν)
    {j : Exit (Coeff n)} (hj : j ∈ ν.support) :
    ∃ (y : Exit (NetTape.Tape n h)) (v : State),
      Bridge H S s P b o u e X A y v ∧ sample P n h j.state = y.value ∧
      run H 19 y.state = PMF.pure v ∧ PrefixIn adapter y.state.mem 19 writes ∧
      SameOutside writes y.state.mem v.mem ∧
      v.mem 220 = y.state.mem 220 ∧ v.mem 227 = y.state.mem 227 ∧ v.mem 222 = y.state.mem 222 ∧
      MoveInit.readPlan A v.mem = request P h A j.state ∧
      QueryRAM.Args b (MoveInit.q P n h) (r P m n h) m n e v.mem ∧
      IssuedClip.Reserved m b (z P n h) u o e v.mem ∧ v.mem 204 = (p P m n h : ℤ) ∧
      v.mem 226 = (MoveInit.q P n h : ℤ) ∧ Guest.Clean (p P m n h) v.mem ∧
      At H v.pc (IssuedClip.dispatchProgram v.pc S) := by
  obtain ⟨y,v,ξ,t,f,d,ht,rfl⟩ := g.path hj
  have obs : sample P n h t.state = y.value := f.observe d ht
  obtain ⟨act,ask,mul,_⟩ := untouched f.paid.frame
  have w := f.ready
  exact ⟨y,v,f,obs,f.paid.law,f.paid.pre,f.paid.frame,act,ask,mul,
    w.read.trans (congrArg (NetTape.prepare A h) obs.symm),w.ports.args,w.ports.reserved,
    w.ports.bank,w.ports.matrix,w.clean,w.site⟩

/-- Complete placed execution. The placement, initial counters and caller
continuation are arbitrary. All bounds and mathematical observations are
external to the machine. Only registers 100 through 104 and 210 through
212, the matrix cells, and the clean tail have prescribed initial data. -/
theorem complete (hs : Spec.ExactSVP S ρ) (full : LinearIndependent ℚ A.col)
    (pos : 0 < e) (rep : QueryRAM.Represents X e A)
    (sourceHigh : 258 ≤ b) (outputHigh : 258 ≤ o)
    (sourceEnd : b + m*n ≤ P) (outputEnd : o+n ≤ P)
    (apart : Disjoint (rg b (m*n)) (rg o n))
    (rank : s.mem 210 = (n : ℤ)) (height : s.mem 211 = (h : ℤ)) (base : s.mem 212 = (P : ℤ))
    (rows : s.mem 100 = (m : ℤ)) (source : s.mem 101 = (b : ℤ)) (scale : s.mem 102 = e)
    (exponent : s.mem 103 = (u : ℤ)) (dest : s.mem 104 = (o : ℤ))
    (left : Edge.TableAt s.mem b X) (clean : Guest.Clean P s.mem)
    (live : s.halted = false) (well : WellFormed s) (site : At H s.pc (code s.pc S)) :
    let T := Rect.cost hs
    let B := cost S T A X e P h s.pc o u
    ∃ ξ : PMF (Exit (Coeff n)), Run H S s P b o u h e X A T ξ ∧
      Segment H s B ξ ∧
      (∀ N ≥ B, run H N s = ξ.bind (fun j => run H (N-j.ticks) j.state)) ∧
      ξ.map (fun j => observation P o h A j.state) =
        ((Draw.fairBits (NetTape.length n h)).bind fun x =>
          let a := NetTape.prepare A h x
          (replies S T a).map fun w => (x,a,w,Moves.clip A u (a.finish w))) ∧
      ξ.map (fun j => (request P h A j.state,Edge.rowView j.state.mem o n)) =
        (((Draw.fairBits (NetTape.length n h)).map (NetTape.prepare A h)).bind fun a =>
          (NetTape.answer (NetCall.service S T) a).map (fun c => (a,Moves.clip A u c))) ∧
      ξ.map Exit.value = (NetTape.draw A (NetCall.service S T) h).map (Moves.clip A u) ∧
      (∃ θ : PMF (Exit (Coeff n) × Coeff n), θ.map Prod.fst = ξ ∧
        θ.map Prod.snd = Weak.draw A S T h ∧ (2:ℝ≥0∞)/3 ≤ θ.toOuterMeasure (matchEvent A u)) ∧
      ∀ j ∈ ξ.support, j.ticks ≤ B ∧ j.state ∈ (run H j.ticks s).support ∧
        j.state.pc = s.pc + (821 + 16*S.length) ∧ j.state.halted = false ∧
        WellFormed j.state ∧ j.state.time ≤ s.time + B ∧ j.state.peak ≤ s.peak + 2*B ∧
        space j.state.mem ≤ s.peak + 2*B ∧
        Classified S P o h u e X A T j (request P h A j.state) ∧
        j.state.mem 214 = (o : ℤ) ∧ Edge.RowAt j.state.mem o j.value ∧
        Edge.TableAt j.state.mem b X ∧
        (∀ i, 258 ≤ i → i < P → i ∉ rg o n → j.state.mem i = s.mem i) ∧
        SameOutside (changes P o h A) s.mem j.state.mem ∧
        P < cursor j.state.mem ∧ cursor j.state.mem ≤ P + increment h A ∧
        Guest.Clean (cursor j.state.mem) j.state.mem := by
  intro T B
  have entry : Entry P b o u h e X s.mem :=
    ⟨⟨sourceHigh,outputHigh,sourceEnd,outputEnd,apart⟩,⟨rank,height,base⟩,
     ⟨rows,source,scale,exponent,dest⟩,left,clean⟩
  obtain ⟨ξ,g⟩ := physical hs full pos rep entry live well site
  refine ⟨ξ,g,g.charged,g.charged.resume,g.joint,g.answer,g.valueLaw,g.compare,?_⟩
  intro j hj
  have out := g.result hj
  have pc := out.pc
  rw [length] at pc
  have peak : space j.state.mem ≤ j.state.peak := out.well
  exact ⟨g.charged.bounded _ hj,g.segment.physical _ hj,pc,out.live,out.well,out.time,
    out.peak,peak.trans out.peak,g.classified hj,out.pointer,out.row,out.left,out.high,
    out.frame,g.cursor hj⟩

/- Fixed machine images and runtime readers. -/
#print axioms ops
#print axioms adapter
#print axioms program
#print axioms frontText
#print axioms code
#print axioms resetOps
#print axioms resetText
#print axioms resetProgram
#print axioms cursor
#print axioms sample
#print axioms request
#print axioms observation

/- Layout, register adapter, placement and charges. -/
#print axioms order
#print axioms Arena.high
#print axioms Arena.layout
#print axioms Caller.keep
#print axioms bank_le
#print axioms next_le
#print axioms limit_eq
#print axioms size
#print axioms deterministic
#print axioms program_length
#print axioms mem_writes
#print axioms sizes
#print axioms safe
#print axioms exactRun
#print axioms runs
#print axioms placed
#print axioms image_eq
#print axioms length
#print axioms embedded
#print axioms parts
#print axioms untouched
#print axioms keep_plan
#print axioms handoff
#print axioms Ready.read
#print axioms Ready.dispatch
#print axioms Ready.ask
#print axioms Ready.classify

/- Physical sequence and preservation. -/
#print axioms Chain.segment
#print axioms mem_joined
#print axioms Run.path
#print axioms physical
#print axioms Local.result
#print axioms Dispatch.frame
#print axioms Bridge.high
#print axioms Bridge.stored
#print axioms Bridge.observe
#print axioms Run.result
#print axioms Run.handoff
#print axioms Run.charged
#print axioms Run.bill

/- Output laws and interpretations. -/
#print axioms Dispatch.parser
#print axioms Dispatch.answer
#print axioms Run.consume
#print axioms Run.fair
#print axioms Run.plans
#print axioms Run.joint
#print axioms Run.answer
#print axioms Run.bufferLaw
#print axioms Run.valueLaw
#print axioms Run.outputLaw
#print axioms Run.weak
#print axioms Called.result
#print axioms Run.classified
#print axioms Run.asked
#print axioms Run.finish
#print axioms Run.zero
#print axioms Run.clipped
#print axioms Run.reaches
#print axioms Run.reaches_reply
#print axioms Run.malformed
#print axioms Dispatch.compare
#print axioms Run.compare
#print axioms Run.weak_eq
#print axioms Run.rank_bound

/- Reuse and boundary checks. -/
#print axioms Bridge.reusable
#print axioms Run.reusable
#print axioms Run.cursor
#print axioms reset_size
#print axioms reset_det
#print axioms frontier_eq
#print axioms reset_safe
#print axioms reset_exact
#print axioms Run.reset
#print axioms unit_ge
#print axioms fuel_le_cost
#print axioms bank_size
#print axioms limit_size
#print axioms fee_bound
#print axioms growth
#print axioms Run.repeatable
#print axioms Boundary.empty_plan
#print axioms Boundary.empty_run
#print axioms Boundary.empty_entry
#print axioms Boundary.empty
#print axioms Boundary.active
#print axioms Boundary.padding
#print axioms Run.badHeader
#print axioms Run.failureBit
#print axioms Run.presentZero
#print axioms Run.threshold
#print axioms Run.outside
#print axioms complete

end CVPRelease.MoveOne
