import ExactCVP.ReleaseOrigMeterBudget

/-!
# The priced prefix at an arbitrary placement

The proof uses the existing 760-instruction text. Its high destination can
contain arbitrary old words. Even in this case the four published arrays
satisfy the switch's shared-input predicate for every nonempty child.
-/

namespace CVPRelease.OrigMeter

open LinftySVP.Algorithm (Program State run instructionCost space)
open LinftySVP.Algorithm.Structured (SameOutside)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose (Runs)
open RootReturn (Data)
open ListSpine (children law variance seed pick arguments Entry ceiling)
open OriginalCast (widen child cut columns rhs chart base)
open ForestLoop (Batch)

variable {m n l f g ch G k H grow v w : ℕ} {D : Data m n} {C : children D}
  {hd : 15*D.d ≤ n} {s u z : State} {P : Program}

section Publication

open LayerTables (plan ports reposition)
open GramRebase (Represents cache)

variable {x : ForestArgs.Args} {p : PickScan.Fraction} {Q : ℚ} {den : ℤ}
  {X : GramCore.Data m (15*x.d+x.tail)} {y : GramCore.Column m}
  {A : Spec.Basis m (15*x.d+x.tail)} {t : Fin m → ℚ}
  {xs : List (Spec.Coeff (15*x.d+x.tail-k))}
  {ctx : LayerTables.Context x p G xs.length m k}

/-- Recover the shared arrays from the two publications, without using
any fact about the unused suffix of memory. -/
theorem published_shared (out : LayerPrice.Published x X y den k G xs p Q ctx z)
    (rep : Represents X y den A t) (full : LinearIndependent ℚ A.col)
    (canonical : cache den X y = LevelReuse.prepare A t) (orig : 0 < x.n)
    (pos : 0 < Q) (eq : (p.num:ℚ)/p.den = Q) (ne : 0 < xs.length) :
    let a := plan x p G xs.length m k ctx
    let q := TreeHead.reader A ctx.cut t Q x.n x.i x.j xs ne
    let b := ports x p G xs.length m k ctx
    FreshForest.Shared true (Batch.fromArgs (reposition x a.next)) b q z.mem := by
  intro a q b
  obtain ⟨old,weight,low,high⟩ := out.weights
  have sums := (low 151 (by decide) (by decide) (by decide)).trans weight.ports.cumulative
  have records := (low 152 (by decide) (by decide) (by decide)).trans weight.ports.table
  have valid : ChartPack.Compatible a den X y q :=
    ⟨rep,full,rfl,rfl,(SpineRise.target_spec pos eq x.n x.i).1.exactValue⟩
  obtain ⟨lines,targets,pairs,_,stride,_⟩ := out.chart.request valid
  have reading := WeightFrame.Result.reader (q := q) weight rep full pos rfl
  have prior (i : ℕ) (lo : x.f ≤ i) (hi : i < (old.mem 113).toNat) : z.mem i = old.mem i := by
    rw [weight.ports.free,Int.toNat_natCast] at hi
    exact high i ((by decide : 256 < 265).trans_le (ctx.high.trans lo)) hi
  obtain ⟨_,sa,ta⟩ := reading.reuse (low 151 (by decide) (by decide) (by decide))
    (low 152 (by decide) (by decide) (by decide)) prior 0 0 0 0
  rw [sums,Int.toNat_natCast] at sa
  rw [records,Int.toNat_natCast] at ta
  refine ⟨⟨rfl,full,pos,orig⟩,LayerTables.fit _ _ _ _ _ _ ctx (q := q) rfl le_rfl,
    ⟨out.count,sums,records,?_,?_,out.chart.base,?_,out.chart.ptr,stride⟩,sa,ta,pairs,?_⟩
  · exact (low 153 (by decide) (by decide) (by decide)).trans weight.ports.rank
  · exact (low 154 (by decide) (by decide) (by decide)).trans weight.ports.original
  · exact (low 156 (by decide) (by decide) (by decide)).trans weight.ports.cut
  · rw [canonical] at lines targets
    change TreeHead.Cached.Chart _ _ _
    refine ⟨a.front,?_,lines,targets⟩
    change a.F + k*(15*x.d+x.tail) + k ≤ a.next
    rw [ChartPack.Plan.next_eq]
    omega

end Publication

/-- The raw seed is outside the write set of all five parts of the prefix. -/
theorem seed_outside (ctx : Context hd f G C) {i : ℕ} (hi : i = 171 ∨ i = 172) :
    i ∉ LayerPrice.writes ctx := by
  have chartKeep : i ∉ ChartPack.writes (chart ctx) :=
    ChartPack.reserved (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [LayerPrice.writes,LayerPrice.tableWrites,LayerPrice.weightWrites,
    LayerPrice.initialWrites,LayerPrice.chartWrites,Finset.mem_union,
    LayerScale.mem_writes,WeightFrame.mem_writes,not_or]
  refine ⟨⟨⟨⟨by omega,?_⟩,?_⟩,⟨?_,chartKeep⟩⟩,?_⟩
  · simp [Transfers.touched,Transfers.writes,Transfers.dest,LayerScale.load]
    omega
  · have high := ctx.high
    omega
  · simp [Transfers.touched,Transfers.writes,Transfers.dest,LayerTables.wire]
    omega
  · simp [Transfers.touched,Transfers.writes,Transfers.dest,LayerTables.bump]
    omega

abbrev Published (ctx : Context hd f G C) (z : State) :=
  LayerPrice.Published (arguments D f) (columns (widen hd) D.A D.t) (rhs D.A D.t)
    (Twice.inputDen D.A D.t) (cut (widen hd) D.A (variance D)) G
    (child (widen hd) D.A (variance D) C) (seed D) (variance D) ctx z

theorem share_at {ctx : Context hd f G C} (pub : Published ctx z)
    (hn : 0 < n) (full : LinearIndependent ℚ D.A.col) (pos : 0 < variance D) (ne) :
    FreshForest.Shared true (Batch.fromArgs (forestArgs D C f)) (outputs D C f)
      (reader hd C ne) z.mem := by
  let e := widen hd
  have both := published_shared pub (OriginalCast.represents e D.A D.t)
    (OriginalCast.full_cast e full) (OriginalCast.canonical e D.A D.t) hn pos rfl ne
  have idx : (arguments D f).i = (Projector.step (OriginalCast.basis e D.A) (variance D) n).index :=
    OriginalCast.index_eq ..
  have lev : (arguments D f).j = Forest.depth (OriginalCast.basis e D.A) (variance D) n := by
    rw [ForestArgs.Args.j,ForestArgs.Args.levels,idx]
    rfl
  change FreshForest.Shared true (Batch.fromArgs (arguments D (chart ctx).next))
    (actualPorts ctx) (TreeHead.reader (OriginalCast.basis e D.A) ctx.cut D.t (variance D)
      n (arguments D f).i (arguments D f).j (child e D.A (variance D) C) ne) z.mem at both
  rw [OriginalCast.base_eq,ports_eq,idx,lev] at both
  exact both

/-- This is the resident input in original column order. It has no clean
tail field. In particular the new weight and chart cells may be dirty. -/
abbrev Resident (D : Data m n) (f g ch : ℕ) (C : children D) (u : State) :=
  LayerPrice.Resident (arguments D f) (GramScale.columns D.A D.t) (GramScale.rhs D.A D.t)
    (Twice.inputDen D.A D.t) g ch (pick D).cut.val C (seed D) u

theorem cast_resident (e : l = n) (src : Resident D f g ch C u) :
    LayerPrice.Resident (arguments D f) (columns e D.A D.t) (rhs D.A D.t)
      (Twice.inputDen D.A D.t) g ch (cut e D.A (variance D)) (child e D.A (variance D) C)
      (seed D) u := by
  subst l
  change Resident D f g ch (SpineLaw.reindex rfl C) u
  rw [SpineLaw.reindex_self]
  exact src

/-- All witnesses refer to the same stopped host run. The charge includes
the move to 146, and the calculated frontier is valid for the shared input. -/
theorem placed_prefix (h : Entry D H g G s) (data : Fields D w) (loc : Site H grow s.pc P.length v)
    (mem : C ∈ (law D).support) (words : Signed C w) (lo : H+14 ≤ f)
    (hi : f ≤ ceiling D H g G grow) (src : Resident D f g ch C u)
    (addr : u.mem 184 = (G:ℤ)) (stored : CacheRAM.Materialized G (LevelReuse.prepare D.A D.t) u.mem)
    (position : u.pc = s.pc+5459) (here : Guest.Placed P u.pc (LayerTables.prefixCode u.pc)) :
    let ctx := context h C lo
    let T := (C.length+1)*prefixUnit n D.a w v
    let F := base D.A (variance D) C f
    let E := LayerPrice.writes ctx
    ∃ z j W, Runs W OriginalCast.prefixText u.mem j E (fun a => a = z.mem) ∧
      PrefixIn OriginalCast.prefixText u.mem j E ∧ WritePrefix P u j E ∧
      SameOutside E u.mem z.mem ∧ run P j u = PMF.pure z ∧ z.halted = false ∧
      j ≤ T ∧ z.time ≤ u.time+T ∧ z.peak ≤ max u.peak (space u.mem+2*T) ∧
      (∃ states ops, GaussRAM.PriceTrace P u z j states ops ∧
        z.time = u.time + ∑ i ∈ Finset.range j, instructionCost (states i).mem (ops i)) ∧
      z.pc = s.pc+6219 ∧ z.mem 113 = (F:ℤ) ∧ z.mem 146 = (F:ℤ) ∧
      z.mem 150 = (C.length:ℤ) ∧ Published ctx z ∧
      (∀ i ≤ j, ∀ y ∈ (run P i u).support, y.mem 171 = (D.x:ℤ) ∧ y.mem 172 = (D.y:ℤ)) ∧
      (∀ ne, FreshForest.Shared true (Batch.fromArgs (forestArgs D C f)) (outputs D C f)
        (reader h.split C ne) z.mem) ∧
      (∀ i ≤ j, ∀ y ∈ (run P i u).support, ∀ q, 256 < q →
        (q < f ∨ F ≤ q) → y.mem q = u.mem q) ∧
      ∀ more, run P (j+more) u = run P more z := by
  intro ctx T F E
  let e := widen h.split
  have hc : ch ≤ f := (Nat.le_add_right ..).trans src.layout.childEnd
  have b := prefix_bounds h data loc mem words lo hi hc
  have fields : LayerPrice.Bounds (arguments D f) (columns e D.A D.t) (rhs D.A D.t)
      (Twice.inputDen D.A D.t) g ch (cut e D.A (variance D)) G
      (child e D.A (variance D) C) (seed D) u.pc (priceWidth n D.a w v) := position.symm ▸ b
  obtain ⟨_,_,z,j,W,r,_,pre,stores,frame,steps,ret,pc,time,peak,pub,_,prior⟩ :=
    LayerPrice.placed_dirty ctx (cast_resident e src) addr (OriginalCast.materialized e stored)
      (OriginalCast.represents e D.A D.t) (OriginalCast.full_cast e h.full) h.positiveWidth
      rfl fields here
  have len : (child e D.A (variance D) C).length = C.length := OriginalCast.child_length e C
  have endAt : (chart ctx).next = F := OriginalCast.base_eq ctx
  have budget : (child e D.A (variance D) C).length.succ * LayerPrice.R (priceWidth n D.a w v)
      = T := congrArg (fun i => (i+1)*prefixUnit n D.a w v) len
  refine ⟨z,j,W,r.toReturn.runs le_rfl rfl,pre,stores,frame,ret,r.live,steps.trans_eq budget,
    time.trans_eq (congrArg (u.time+·) budget),?_,r.trace,?_,?_,?_,?_,pub,?_,
    share_at pub h.positive h.full h.positiveWidth,?_,r.resume⟩
  · exact peak.trans_eq (congrArg (fun i => max u.peak (space u.mem+2*i)) budget)
  · rw [pc,position]
  · exact pub.next.trans (congrArg Nat.cast endAt)
  · exact pub.free.trans (congrArg Nat.cast endAt)
  · exact pub.count.trans (congrArg Nat.cast len)
  · intro i hi y hy
    have keep := r.during hi hy
    exact ⟨(keep _ (seed_outside ctx (.inl rfl))).trans src.num,
      (keep _ (seed_outside ctx (.inr rfl))).trans src.den⟩
  · intro i hi y hy q high away
    exact prior i hi y hy q high (away.imp_right (fun hq => endAt.trans_le hq))

#print axioms LayerPrice.text
#print axioms OriginalCast.prefixText
#print axioms LayerTables.prefixCode
#print axioms published_shared
#print axioms seed_outside
#print axioms share_at
#print axioms cast_resident
#print axioms placed_prefix

end CVPRelease.OrigMeter
