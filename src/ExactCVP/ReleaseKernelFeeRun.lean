import ExactCVP.ReleaseKernelFeeRate

/-!
# The linked text at an arbitrary host position

The gate trace needs no condition on the unused high bank. The full
execution corollary reuses the original kernel's source interface and
stopped law. No additional workspace or call instruction is supplied.
-/

namespace CVPRelease.KernelFee

open CVP.Parameters (Fits)
open LinftySVP.Algorithm (Program State Memory WellFormed run peak_le_initial_plus_twice_elapsed)
open LinftySVP.Algorithm.Structured (At SameOutside)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open GroupGate (Data Input)
open GroupKernel (finish program funds price growth)
open GroupVisit (increment)
open Spec (Basis Coeff)

variable {m n w pc len b K j f target : ℕ} {D : Data m n} {a : D.Draw} {P Z : Program}
  {s z : State} {T : ℕ → ℕ} {ρ δ : ℝ} {A : Basis m n} {t t₁ t₂ : Fin m → ℚ}

/-- Even if the gate rejects, the emitted part of the ID stream and
a full quota of subsequent increments fit the same reservation. -/
theorem draw_growth (pos : 0 < D.u) (a : D.Draw) (w : ℕ) :
    D.next a + D.Q * increment D w ≤ D.p + growth D w := by
  have e : D.e a ≤ D.Q := (BucketJoint.emitted_bound a).trans (min_le_right ..)
  have front : (D.src a).d ≤
      D.p + BucketDraw.len D.u n + D.u*n + 8*D.u + 1 + 2*D.Q :=
    BucketJoint.frontier_bound pos e
  have space : GroupBuild.space (D.e a) D.v m n ≤ GroupBuild.space D.Q D.v m n := by
    unfold GroupBuild.space
    gcongr
  rw [Data.next, Data.plan, GroupBuild.plan_end]
  unfold growth
  split <;> omega

theorem current (d : GrowthSizes D w b) (ptr : D.p.size ≤ b) (pos : 0 < D.u)
    (count : j ≤ D.Q) (used : f ≤ D.next a + j * increment D w) :
    f ≤ D.p + G n b ∧ f.size ≤ growthBits n b + 1 := by
  have le := (used.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _)).trans
    (draw_growth pos a w)
  exact ⟨le.trans (Nat.add_le_add_left (growth_le d) _), frontier_bits d ptr le⟩

/-- The real visit invariant supplies the cursor and count inequalities. -/
theorem store_bounds {ds : List (Coeff n)} {x : Option (Coeff n)} {mem : Memory} {balance : ℕ}
    (d : GrowthSizes D w b) (ptr : D.p.size ≤ b) (pos : 0 < D.u)
    (st : GroupState.Store D a P s A t (funds D Z K w pc) (increment D w)
      ds balance x mem j f) :
    D.p ≤ f ∧ f ≤ D.p + G n b ∧ f.size ≤ growthBits n b + 1 := by
  refine ⟨st.free, current (a := a) d ptr pos st.index ?_⟩
  rw [Data.next, ite_eq_left st.accepted]
  exact st.cap

theorem gate_placed (site : Guest.Placed P pc (program pc Z)) :
    At P pc (GroupGate.jointProgram pc) := by
  unfold program GroupCycle.program GroupEntry.program at site
  exact Compile.placed_left (Compile.placed_left site)

/-- Placement bounds the PC, so a caller may supply just its host length. -/
theorem placed_sizes (d : GrowthSizes D w b) (rank : n ≤ b) (ptr : D.p.size ≤ b)
    (host : P.length.size ≤ b) (site : Guest.Placed P pc (program pc Z)) :
    Sizes D w pc P.length b :=
  ⟨d, rank, ptr, (JoinEnvelope.placement (gate_placed site)).2.1.trans host, host⟩

theorem gate (d : Sizes D w s.pc P.length b) (input : Input D s.mem)
    (words : JoinEnvelope.Incoming D w) (live : s.halted = false)
    (site : Guest.Placed P s.pc (program s.pc Z)) (K : ℕ) :
    JoinEnvelope.Contract D P s (D.factor * Unit D.c Z K n b) := by
  have sizes : JoinEnvelope.Sizes D P.length b :=
    ⟨d.rows,d.rank,d.pointer,d.left,d.right,d.host,JoinEnvelope.incoming_mono words d.words⟩
  have unit : JoinEnvelope.unitCost b ≤ Unit D.c Z K n b :=
    (unitCost_mono (show b ≤ 7*b by omega)).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
        ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  exact JoinEnvelope.execute input live (gate_placed site)
    ((JoinEnvelope.estimate input sizes).mono (Nat.mul_le_mul_left _ unit))

/-- Physical prefix and deterministic post-draw run of the linked gate,
with the same fee and a draw-independent additive bound. -/
theorem gate_trace (d : Sizes D w s.pc P.length b) (input : Input D s.mem)
    (words : JoinEnvelope.Incoming D w) (live : s.halted = false)
    (site : Guest.Placed P s.pc (program s.pc Z)) (K : ℕ) :
    let cap := D.factor * Unit D.c Z K n b
    PrefixIn GroupGate.jointText s.mem
      (BucketDraw.ticks D.u n + ParityRows.clientTicks D.u n (BucketDraw.k D.u))
      (BucketDraw.writes D.u n D.p ∪
        ParityRows.clientWrites (BucketDraw.xp D.u n D.p) (BucketDraw.l D.u n D.p)
          (BucketDraw.r D.u n D.p) D.u n) ∧
    ∀ a : D.Draw, ∃ y z k,
      let E := BucketJoint.tailWrites D.p D.Q D.xs a ∪ GroupGate.writes D a
      y ∈ (run P (BucketDraw.ticks D.u n) s).support ∧
      run P k y = PMF.pure z ∧
      Runs (GroupGate.tailWindow D a (D.width s.mem)) GroupGate.afterDraw y.mem k E
        (fun mem => mem = z.mem ∧ GroupGate.Output D a mem) ∧
      PrefixIn GroupGate.afterDraw y.mem k E ∧ SameOutside E y.mem z.mem ∧
      JoinEnvelope.Exit D P s cap a z (BucketDraw.ticks D.u n + k) ∧
      D.next a ≤ D.p + G n b ∧ (D.next a).size ≤ growthBits n b + 1 := by
  intro cap
  obtain ⟨pre,start,mid,stop,duration,extra,_,trace⟩ := (gate d input words live site K).trace
  refine ⟨pre,fun a => ?_⟩
  obtain ⟨ex,mem,det,runs,prefixes,frame,_⟩ := trace a
  have loc := current (a := a) (j := 0) (f := D.next a) d.toGrowthSizes d.pointer
    input.layout.pos (Nat.zero_le _) (Nat.le_add_right ..)
  refine ⟨start a,stop a,duration a + extra a,mem,det,runs,prefixes,frame,?_,loc⟩
  simpa only [GroupGate.elapsed, BucketJoint.total, Nat.add_assoc] using ex

/-- Read back the published frontier directly from register 173. -/
theorem returned {x : Option (Coeff n)} (d : GrowthSizes D w b) (ptr : D.p.size ≤ b)
    (out : GroupState.Result D s (finish pc Z) (funds D Z K w pc) x z) :
    let next := (z.mem 173).toNat
    D.p ≤ next ∧ next ≤ D.p + G n b ∧ next.size ≤ growthBits n b + 1 ∧
      Guest.Clean next z.mem ∧ GroupEngine.OutputRow n (w+2) next z.mem x := by
  obtain ⟨f,word,lo,hi,clean,row⟩ := out.1.row
  have le : f ≤ D.p + growth D w := hi
  simp only [word,Int.toNat_natCast]
  exact ⟨lo,le.trans (Nat.add_le_add_left (growth_le d) _),frontier_bits d ptr le,clean,row⟩

/-- The same distribution witnesses the physical cost and the observed
coefficient law. The optional answer may be absent on any support path. -/
theorem execute (fit : Fits D.c ρ δ) (calls : Signed.Calls Z T)
    (rate : ∀ N : ℕ, 2 ≤ N → (T N : ℝ) ≤ K * (N : ℝ) ^ (3 - δ))
    (src : GroupVisit.Source D A t t₁ t₂ s (funds D Z K w s.pc) target w)
    (live : s.halted = false) (wf : WellFormed s)
    (site : Guest.Placed P s.pc (program s.pc Z)) (d : Sizes D w s.pc P.length b) :
    let cap := D.factor * Unit D.c Z K n b
    let law := DenseCoeff.law D.c A t t₁ t₂ D.shift D.xs D.ys Z T
    price D P Z s K w ≤ cap ∧ growth D w ≤ G n b ∧
    ∃ μ, FlagImage.Stage P s cap law
      (GroupState.Result D s (finish s.pc Z) (funds D Z K w s.pc)) μ ∧
      μ.map (fun y => GroupEngine.read n y.state.mem) = law ∧
      ∀ y ∈ μ.support, let f := (y.state.mem 173).toNat
        y.ticks ≤ cap ∧ y.state.time ≤ s.time + cap ∧ y.state.peak ≤ s.peak + 2*cap ∧
        D.p ≤ f ∧ f ≤ D.p + G n b ∧ f.size ≤ growthBits n b + 1 ∧
        Guest.Clean f y.state.mem ∧ GroupEngine.OutputRow n (w+2) f y.state.mem y.value := by
  intro cap law
  have le := price_le d src.input src.fit Z K
  obtain ⟨μ,runAt,observed⟩ := GroupKernel.execute fit calls rate src live wf site
  have stage := SearchFork.weaken runAt le
  refine ⟨le,growth_le d.toGrowthSizes,μ,stage,observed,?_⟩
  intro y hy
  obtain ⟨out,time⟩ := stage.post y hy
  have peak := peak_le_initial_plus_twice_elapsed P _ s _ wf (stage.segment.physical y hy)
  have elapsed : y.state.time - s.time ≤ cap := Nat.sub_le_iff_le_add'.mpr time
  exact ⟨stage.segment.bounded y hy,time,
    peak.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ elapsed) _),
    returned d.toGrowthSizes d.pointer out⟩

#print axioms GroupKernel.program
#print axioms GroupGate.jointText
#print axioms GroupGate.afterDraw
#print axioms draw_growth
#print axioms current
#print axioms store_bounds
#print axioms placed_sizes
#print axioms gate_trace
#print axioms returned
#print axioms execute

end CVPRelease.KernelFee
