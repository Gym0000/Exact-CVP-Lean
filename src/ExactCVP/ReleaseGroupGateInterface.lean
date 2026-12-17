import ExactCVP.ReleaseGroupGatePending

/-! # Public interfaces for raw words and clobbered registers -/

namespace CVPRelease.GroupGate

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Coeff)
open Edge (TableAt RowAt ExactRun)
open GroupBuild (Below)
open TileRows (hashPairs chosen)
open FlexBucket (emitted pairedIDs)


variable {m n : ℕ} {D : Data m n} {a : D.Draw} {P : Program} {s y z : State} {i k w : ℕ}

/-- Row-major interface with no assumptions on tags, widths, output
capacity values or disjointness between the six readable regions. -/
theorem Input.of_words {t : Memory}
    (pos : 0 < D.u) (lo : 258 ≤ D.rows) (sep : D.rows + D.u*n ≤ D.p)
    (matrix : Below D.p D.matrix (m*n)) (first : Below D.p D.first m)
    (second : Below D.p D.second m) (other : Below D.p D.other (D.v*n))
    (shift : Below D.p D.offset n) (ports : Ports D t)
    (worker : BucketDraw.Entry t D.u n D.Q D.rows D.p)
    (mat : WordsAt t D.matrix (zm (Matrix.of D.C.matrix)))
    (f : WordsAt t D.first (List.ofFn D.C.first))
    (g : WordsAt t D.second (List.ofFn D.C.second))
    (xs : WordsAt t D.rows (D.xs.flatMap List.ofFn))
    (ys : WordsAt t D.other (D.ys.flatMap List.ofFn))
    (h : WordsAt t D.offset (List.ofFn D.shift)) : Input D t :=
  ⟨⟨pos,lo,⟨by omega,sep⟩,matrix,first,second,other,shift⟩,
    ⟨ports,Edge.tableAt_iff_words.mpr mat,Edge.rowAt_iff_words.mpr f,Edge.rowAt_iff_words.mpr g,
      ParityRows.raw_iff.mpr xs,ParityRows.raw_iff.mpr ys,Edge.rowAt_iff_words.mpr h⟩,worker⟩

/-- The data and persistent ports can instead be supplied at the worker's
return. Its own paid frame then reconstructs all original conditions. -/
theorem Input.of_return (l : Layout D) (r : Resident D y.mem) (d : D.Paid P s a y i) :
    Input D s.mem := by
  have saved (j : ℕ) (lo : 46 ≤ j) (hi : j < 200) := (d.frame.saved j lo hi).symm
  have b := d.frame.inputs
  refine ⟨l,r.keep l (fun j lo hi => saved j (by omega) (by omega))
    (fun j hi lt => (d.frame.high j hi (.inl lt)).symm),?_⟩
  constructor <;> rw [saved _ (by decide) (by decide)]
  exacts [b.count,b.rank,b.quota,b.rows,b.base]

/-- After an accepted return the sort has used 206, 207 and 208, and
215 denotes the other-list work row. Register 209 still has its worker
meaning on *both* exits. The copied header is the stable interface. -/
theorem Outcome.ports (o : Outcome D P s a z k) :
    z.mem 209 = (BucketDraw.l D.u n D.p : ℤ) ∧
    z.mem 252 = (D.K a : ℤ) ∧ z.mem 253 = (D.base : ℤ) ∧
    z.mem 254 = (if D.K a ≤ D.Q then 1 else 0) ∧
    (D.Pass a →
      z.mem 206 = 0 ∧ z.mem 207 = ((D.plan a).tab : ℤ) ∧
      z.mem 208 = ((D.plan a).stop : ℤ) ∧ z.mem 215 = ((D.plan a).right.work : ℤ) ∧
      z.mem 219 = ((D.plan a).right.out : ℤ) ∧ z.mem 224 = (D.base : ℤ) ∧
      z.mem 248 = ((D.src a).d : ℤ) ∧ z.mem 249 = ((D.plan a).next : ℤ)) := by
  obtain ⟨t,_,j,_,d,x⟩ := o.via
  have old : BucketDraw.Desc t.mem D.u n D.Q D.p := d.output.loaded.1
  obtain ⟨_,_,_,_,_,_,_,_,left,_⟩ := old
  have f := x.kept j le_rfl z (by rw [x.result]; simp)
  refine ⟨f.index.trans left,o.output.count,o.output.base,o.output.emit,?_⟩
  intro ok
  have b := o.output.built ok
  have p := (o.output.input ok).ports
  exact ⟨b.order.slots.sorted.done,b.order.slots.result.saved.table,b.order.scratch,
    b.other.input.args.work,b.other.input.args.out,p.ids,p.free,b.next⟩

/-- The last word before the stream remains a sentinel. Empty streams
and unused descriptor capacity require no special allocation rule. -/
theorem Outcome.space (o : Outcome D P s a z k) (pos : 0 < D.u) :
    z.mem (D.base-1) = s.mem (D.base-1) ∧
    D.next a ≤ D.p + BucketDraw.len D.u n + D.u*n + 8*D.u + 1 + 2*D.Q +
      GroupBuild.space D.Q D.v m n ∧
    ∀ j ≥ D.next a, z.mem j = s.mem j := by
  obtain ⟨_,_,_,_,d,_⟩ := o.via
  have high : 258 ≤ D.p := d.high
  have base := D.past
  have bound : (D.src a).d ≤ D.p + BucketDraw.len D.u n + D.u*n + 8*D.u + 1 + 2*D.Q :=
    BucketJoint.frontier_bound pos ((BucketJoint.emitted_bound a).trans (min_le_right ..))
  have size : D.e a ≤ D.Q := (BucketJoint.emitted_bound a).trans (min_le_right ..)
  have next : (D.src a).d ≤ D.next a := after_ids D a
  have atBase : D.base ≤ (D.src a).d := Nat.le_add_right ..
  refine ⟨o.frame.high _ (by omega) (.inr (.inl rfl)),?_,
    fun j hj => o.frame.high j (by omega) (.inr (.inr hj))⟩
  rw [Data.next,Data.plan,GroupBuild.plan_end]
  split
  · exact Nat.add_le_add bound (by unfold GroupBuild.space; gcongr)
  · exact bound.trans (Nat.le_add_right ..)

/-- A single physical exit from a paid worker, without any width,
coin-tape, temporary register or emission assumption supplied by the caller. -/
theorem suffix (l : Layout D) (r : Resident D y.mem) (d : D.Paid P s a y i)
    (place : At P y.pc (program y.pc)) :
    ∃ z k, Execution D a (D.width y.mem) P y z k ∧
      Runs (D.window a (D.width y.mem)) code y.mem (D.ticks a) (writes D a)
        (fun u => u = z.mem ∧ Output D a u) ∧
      run P k y = PMF.pure z ∧ z.pc = y.pc+447 ∧ z.halted = false ∧
      PrefixIn code y.mem k (writes D a) ∧ SameOutside (writes D a) y.mem z.mem ∧
      k ≤ D.fuel ∧ z.time ≤ y.time + D.charge (D.width y.mem) P.length ∧
      (∀ j ≤ k, ∀ t ∈ (run P j y).support, Frame D a s.mem t.mem) ∧
      z.mem 255 = (if D.u + D.v + D.K a ≤ D.Q then 0 else 1) ∧
      (z.mem 255 = 1 → k ≤ 16 ∧ BudgetGate.AccessBelow P y k 257 ∧
        (∀ p, 256 < p → z.mem p = y.mem p) ∧
        ∀ (M : Type → Type) [Monad M] (B : Spec.Basis m n) (t t₁ t₂ : Fin m → ℚ)
          (draw : DenseCoeff.Interpreter n M),
          DenseCoeff.onDrawWith D.c B t t₁ t₂ D.shift D.xs D.ys draw a = pure none) ∧
      (z.mem 255 = 0 → y.mem 215 = 1 ∧ z.mem 248 = (BucketJoint.next y.mem : ℤ) ∧
        D.Built a z.mem ∧ D.BuildEntry a z.mem ∧
        GroupSlice.records D.xs.get (D.ids a) = hashPairs a D.xs ∧
        readRaw n z.mem = hashPairs a D.xs ∧
        ∃ key, GroupOrder.Handoff (D.plan a).sorted (D.plan a).tab (D.plan a).desc
          (hashPairs a D.xs) key z.mem) := by
  have h := Input.of_return l r d
  obtain ⟨z,k,x⟩ := placed l (entry_of_paid h d) r.bounds d.live place
  refine ⟨z,k,x,x.runs,x.result,x.pc,x.live,x.prefixIn,x.path.exactRun.frame,
    x.bound,x.paid,fun j hj t ht => frame h d (x.kept j hj t ht),x.output.reject,?_,?_⟩
  · intro bad
    obtain ⟨budget,access,saved⟩ := x.reject_word bad
    exact ⟨budget,access,saved,fun _ _ B t t₁ t₂ draw =>
      x.output.rejected_none B t t₁ t₂ draw bad⟩
  · intro yes
    have ok := x.output.decision.1.mp yes
    obtain ⟨emitted,free⟩ := (x.output.agrees d).2.2.2.2 yes
    exact ⟨emitted,free,x.output.built ok,x.output.input ok,D.raw a ok,x.output.raw ok,
      _,x.output.handoff ok⟩

#print axioms Input.of_words
#print axioms Input.of_return
#print axioms Outcome.ports
#print axioms Outcome.space
#print axioms suffix

end CVPRelease.GroupGate
