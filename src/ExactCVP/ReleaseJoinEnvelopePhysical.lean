import ExactCVP.ReleaseJoinEnvelopeCost

/-!
# The original 770 instructions at an arbitrary placement

The first 50 instructions draw the tape. The remaining 720 instructions
have a deterministic trace from that actual draw state. The return time
can depend on the draw, so protection stops at each draw's own return.
-/

namespace CVPRelease.JoinEnvelope

open LinftySVP.Algorithm (Memory Program State run)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open GroupGate (Data Input Outcome Joint Chain jointWrites jointProgram elapsed)

variable {m n b k fee : ℕ} {D : Data m n} {P : Program} {s z : State} {a : D.Draw}

/-- All three allowances use one caller-selected numerical budget. -/
structure Estimate (D : Data m n) (mem : Memory) (len fee : ℕ) : Prop where
  charge : D.jointCharge mem len ≤ fee
  fuel : D.jointFuel ≤ fee
  room : ∀ a, D.next a ≤ D.p + fee

theorem estimate {mem : Memory} {len : ℕ} (h : Input D mem) (d : Sizes D len b) :
    Estimate D mem len (D.factor * unitCost b) := by
  obtain ⟨t,k,r⟩ := bounds h d
  exact ⟨t,k,r⟩

theorem Estimate.mono {mem : Memory} {len upper : ℕ} (e : Estimate D mem len fee)
    (le : fee ≤ upper) : Estimate D mem len upper :=
  ⟨e.charge.trans le, e.fuel.trans le, fun a => (e.room a).trans (Nat.add_le_add_left le _)⟩

/-- A supported physical return. The original outcome includes the two
actual runs, their exact durations, the full pair count and the output ABI. -/
structure Exit (D : Data m n) (P : Program) (s : State) (fee : ℕ)
    (a : D.Draw) (z : State) (k : ℕ) : Prop extends Outcome D P s a z k where
  ticks : k ≤ fee
  clock : z.time ≤ s.time + fee
  outside : SameOutside (jointWrites D a) s.mem z.mem
  old : ∀ j, 256 < j → j < D.p → z.mem j = s.mem j
  above : ∀ j ≥ D.next a, z.mem j = s.mem j
  clean : Guest.Clean D.p s.mem → Guest.Clean (D.next a) z.mem
  frontier : D.p < D.next a ∧ D.next a ≤ D.p + fee
  observed : (GroupGate.observe D.u n z).next = D.next a
  success : z.mem 255 = 0 → z.mem 249 = (D.next a : ℤ) ∧ D.Built a z.mem
  failed : z.mem 255 = 1 ↔ D.Q < D.total a
  absent : D.Q < D.K a → z.mem 254 = 0 ∧ z.mem 255 = 1 ∧ D.next a = D.base

theorem exit_of_outcome (h : Input D s.mem) (e : Estimate D s.mem P.length fee)
    (o : Outcome D P s a z k) : Exit D P s fee a z k := by
  obtain ⟨old,above,clean,word⟩ := returned h o
  refine ⟨o,o.bound.trans e.fuel,o.time.trans (Nat.add_le_add_left e.charge _),
    o.frame.outside,old,above,clean,⟨past D a,e.room a⟩,
    congrArg GroupGate.View.next o.view,
    fun ok => ⟨word ok,o.output.built (o.output.decision.1.mp ok)⟩,
    o.output.decision.2.1,?_⟩
  intro excess
  exact ⟨o.output.emit.trans (ite_eq_right (not_le.mpr excess)),
    o.output.decision.2.1.mpr (excess.trans_le (Nat.le_add_left ..)),nonemission a excess⟩

theorem Exit.oversize (x : Exit D P s fee a z k) (large : D.Q < D.u ∨ D.Q < D.v) :
    z.mem 255 = 1 ∧ D.next a = D.base + 2*D.e a := by
  have bad : D.Q < D.total a := by unfold Data.total; omega
  exact ⟨x.failed.mpr bad, ite_eq_right (not_le.mpr bad)⟩

/-- A single stopped law. The segment's resume equation uses the unused
fuel of each exit separately, including both sorts of rejection. -/
structure Contract (D : Data m n) (P : Program) (s : State) (fee : ℕ) : Prop
    extends Estimate D s.mem P.length fee where
  entry : Input D s.mem
  placed : At P s.pc (jointProgram s.pc)
  law : ∃ μ : PMF (Flow.Exit D.Draw), Joint D P s μ ∧ Flow.Segment P s fee μ ∧
    μ.map Flow.Exit.value = Truncate.uniform D.Draw ∧
    ∀ x ∈ μ.support, Exit D P s fee x.value x.state x.ticks

theorem execute (h : Input D s.mem) (live : s.halted = false)
    (place : At P s.pc (jointProgram s.pc)) (e : Estimate D s.mem P.length fee) :
    Contract D P s fee := by
  obtain ⟨μ,j⟩ := GroupGate.joint h live place
  have seg : Flow.Segment P s fee μ :=
    ⟨fun x hx => (j.segment.bounded x hx).trans e.fuel, j.segment.physical,
      fun N hn => j.segment.resume N (e.fuel.trans hn)⟩
  exact ⟨e,h,place,μ,j,seg,j.uniform,fun x hx => exit_of_outcome h e (j.supported x hx)⟩

theorem physical (h : Input D s.mem) (d : Sizes D P.length b)
    (live : s.halted = false) (place : At P s.pc (jointProgram s.pc)) :
    Contract D P s ((Meter.limit D.c n + D.u + D.v + 1) * unitCost b) :=
  execute h live place (estimate h d)

theorem Contract.realize (c : Contract D P s fee) (a : D.Draw) :
    ∃ z k, Exit D P s fee a z k := by
  obtain ⟨_,j,_⟩ := c.law
  obtain ⟨x,_,_,o⟩ := j.realize a
  exact ⟨x.state,x.ticks,exit_of_outcome c.entry c.toEstimate o⟩

/-- Even on a rejection the caller can read the first free word from the
return header. In particular stale 249 is never used on that branch. -/
theorem Exit.rejected (x : Exit D P s fee a z k) (bad : z.mem 255 = 1) :
    D.next a = (z.mem 253).toNat + 2*(if z.mem 254 = 1 then (z.mem 252).toNat else 0) ∧
    ∃ y i j, k = i+j ∧ D.Paid P s a y i ∧ run P j y = PMF.pure z ∧
      j ≤ 16 ∧ BudgetGate.AccessBelow P y j 257 ∧ ∀ p, 256 < p → z.mem p = y.mem p := by
  obtain ⟨y,i,j,eq,worker,gate⟩ := x.via
  refine ⟨?_,y,i,j,eq,worker,gate.result,gate.reject_word bad⟩
  have read := x.observed.symm
  simpa only [GroupGate.observe,bad,one_ne_zero,↓reduceIte] using read

/-- The jointly safe prefix and the per-draw deterministic suffix are
certified at their true lengths. All intermediate costs use the same fee. -/
theorem Contract.trace (c : Contract D P s fee) :
    PrefixIn GroupGate.jointText s.mem
      (BucketDraw.ticks D.u n + ParityRows.clientTicks D.u n (BucketDraw.k D.u))
      (BucketDraw.writes D.u n D.p ∪
        ParityRows.clientWrites (BucketDraw.xp D.u n D.p) (BucketDraw.l D.u n D.p)
          (BucketDraw.r D.u n D.p) D.u n) ∧
    ∃ start mid finish duration extra, Chain D P s start mid finish duration extra ∧
      ∀ a, let E := BucketJoint.tailWrites D.p D.Q D.xs a ∪ GroupGate.writes D a
        let j := duration a + extra a
        let k := elapsed duration extra a
        Exit D P s fee a (finish a) k ∧
        (start a) ∈ (run P (BucketDraw.ticks D.u n) s).support ∧
        run P j (start a) = PMF.pure (finish a) ∧
        Runs (GroupGate.tailWindow D a (D.width s.mem)) GroupGate.afterDraw (start a).mem j E
          (fun mem => mem = (finish a).mem ∧ GroupGate.Output D a mem) ∧
        PrefixIn GroupGate.afterDraw (start a).mem j E ∧
        SameOutside E (start a).mem (finish a).mem ∧
        ∀ i ≤ k, ∀ y, BucketJoint.During P s (start a) (BucketDraw.ticks D.u n) i y →
          y.halted = false ∧ i ≤ fee ∧ y.time ≤ s.time + fee ∧
          SameOutside (jointWrites D a) s.mem y.mem ∧
          (∀ p, 256 < p → (p < D.p ∨ D.next a ≤ p) → y.mem p = s.mem p) ∧
          (Guest.Clean D.p s.mem → Guest.Clean (D.next a) y.mem) := by
  obtain ⟨_,joint,_⟩ := c.law
  obtain ⟨start,mid,finish,duration,extra,path,_⟩ := joint.coupled
  refine ⟨GroupGate.prefixIn c.entry,start,mid,finish,duration,extra,path,?_⟩
  intro a E j k
  have x := exit_of_outcome c.entry c.toEstimate (path.result a)
  have suffix := path.after_draw a
  refine ⟨x,path.worker.first.physical (Truncate.mem_uniform a),?_,
    suffix.runs ⟨rfl,x.output⟩,suffix.writes,suffix.frame,?_⟩
  · rw [show j = duration a + extra a from rfl,LinftySVP.Algorithm.run_add,
      (path.worker.tail a).ret.result,PMF.pure_bind,(path.suffix a).result]
  · intro i hi y hy
    obtain ⟨live,frame,_,_,high,time⟩ := path.prefix_frame a hi hy
    refine ⟨live,hi.trans x.ticks,time.trans (Nat.add_le_add_left c.charge _),frame,
      fun p hp sep => high p hp (sep.imp_right Or.inr),?_⟩
    intro clean p hp
    have le := (past D a).le.trans hp
    exact (high p (by have := c.entry.layout.high; omega) (.inr (.inr hp))).trans (clean p le)

end CVPRelease.JoinEnvelope
