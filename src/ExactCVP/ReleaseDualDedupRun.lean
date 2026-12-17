import ExactCVP.ReleaseDualDedupFrame

/-! # One execution of both scans, selections, and pairs of gathers -/

namespace CVPRelease.DualDedup

open LinftySVP.Algorithm (Memory Program State bits addressBits run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Split (IntTable)
open DedupPayload (autoDedup dataWidth autoTicksFor autoRate)
open LabelMaterial (Pairs IdsAt idTable mids deltas)
open Edge (TableAt FitsTable)

open Edge (ExactRun)
variable {W : Window} {x y p F r m u n a k : ℕ} {s v z : Memory}
  {X Y : IntTable r m} {D : IntTable r 2}

theorem append_exact {b c : Text} {E G : Finset ℕ} {j : ℕ}
    (left : ExactRun W b s v k E) (right : ExactRun W c v z j G) :
    ExactRun W (.seq b c) s z (k+j) (E ∪ G) :=
  ⟨left.steps.seq right.steps, left.frame.union_trans right.frame,
    prefixIn_seq left.steps left.writes right.writes⟩

/-- The intermediate memory is an actual entry into autoDedup. The tick witness
accounts for its data-dependent branches in addition to the seven allocation ops. -/
structure PassTrace (W : Window) (x p F : ℕ) {r m : ℕ} (X : IntTable r m)
    (D : IntTable r 2) (s v : Memory) (k : ℕ) : Prop where
  path : ExactRun W pass s v k (passWrites x F X)
  bound : k ≤ passTicks X
  call : ∃ b j, k = 7+j ∧ ExactRun W (block allocOps) s b 7 allocRegs ∧
    DedupPayload.AutoInput (bases x F r) p (payload F r m) X D b ∧
    ExactRun W autoDedup b v j
      (DedupPayload.autoWrites (bases x F r) (payload F r m) r m (kept X).length) ∧
    DedupPayload.Result b (bases x F r) p (payload F r m) (dataWidth X) X D v
  ptr : Pointers 22 217 221 216 F r m (kept X).length v
  dense : Dense F X D v
  next : v 234 = (advance F r m : ℤ)
  count : v 211 = (r : ℤ)
  dim : v 212 = (m : ℤ)
  pairs : v 220 = (p : ℤ)
  measured : v 213 = (dataWidth X : ℤ)

theorem pass_exact (hx : Before F x (r*m)) (hp : Before F p (r*2))
    (endpt : advance F r m ≤ W.hi) (args : PassArgs x p F r m s)
    (data : TableAt s x X) (ids : TableAt s p D)
    (hw : DistinctRows.width r m (dataWidth X) ≤ W.width)
    (wide : FitsTable (W.env 0).width D) :
    ∃ v k, PassTrace W x p F X D s v k := by
  have lay := pass_layout hx hp endpt
  obtain ⟨b, alloc, reg, next⟩ := alloc_exact lay.rows.sort.pack.destHigh endpt (dim_word hw) args
  have ready : DedupPayload.AutoInput (bases x F r) p (payload F r m) X D b :=
    ⟨reg, before_table hx (fun i hi _ => alloc_high alloc.frame i hi) data,
      before_table hp (fun i hi _ => alloc_high alloc.frame i hi) ids⟩
  obtain ⟨v, j, steps, bound, post, fr, pre⟩ :=
    DedupPayload.auto_run_precise lay ready hw wide
  have body : ExactRun W autoDedup b v j
      (DedupPayload.autoWrites (bases x F r) (payload F r m) r m (kept X).length) :=
    ⟨steps, fr, pre⟩
  have keep := DedupPayload.preserved lay (kept_le X) fr
  have out := post.input.args
  refine ⟨v, 7+j, append_exact alloc body, Nat.add_le_add_left bound _,
    ⟨b, j, rfl, alloc, ready, body, post⟩,
    ⟨post.count, out.rows.dest, out.dstPtr, out.rows.ids⟩,
    ⟨post.selected.read, DedupPayload.materialized_at post.rows,
      DedupPayload.materialized_at post.pairs⟩, ?_, out.rows.pack.rows, out.rows.pack.dim,
    out.srcPtr, out.rows.pack.exponent⟩
  exact (keep.reg _ (by decide) (by decide) (by decide) (by decide)).trans next

/-- Both dense projections in *one* return memory. The length in 235 governs
the first result, and 22 governs the second. -/
structure Result (F : ℕ) {r m : ℕ} (X Y : IntTable r m) (D : IntTable r 2)
    (v : Memory) : Prop where
  mid : Dense F X D v
  delta : Dense (advance F r m) Y D v
  w : Pointers 235 236 237 238 F r m (kept X).length v
  z : Pointers 22 217 221 216 (advance F r m) r m (kept Y).length v
  next : v 234 = (finish F r m : ℤ)
  count : v 211 = (r : ℤ)
  dim : v 212 = (m : ℤ)

/-- Exact cut points for the two autoDedup invocations, including both
adapters. No arithmetic equality between their two durations is required. -/
structure Trace (W : Window) (x y p F : ℕ) {r m : ℕ} (X Y : IntTable r m)
    (D : IntTable r 2) (s v : Memory) (k : ℕ) : Prop where
  path : ExactRun W dualDedup s v k (writes x y F X Y)
  bound : k ≤ ticks X Y
  result : Result F X Y D v
  stages : ∃ b c d i j, k = 6+(i+(7+j)) ∧
    ExactRun W (block enterOps) s b 6 enterRegs ∧
    PassTrace W x p F X D b c i ∧ ExactRun W (block switchOps) c d 7 switchRegs ∧
    PassTrace W y p (advance F r m) Y D d v j

/-- A common analysis window suffices. Neither its extent nor its bit
allowance is passed to the text. -/
theorem exact_in (l : Layout x y p F r m) (h : Input x y p F X Y D s)
    (endpt : finish F r m ≤ W.hi)
    (hw : DistinctRows.width r m (dataWidth X) ≤ W.width)
    (hz : DistinctRows.width r m (dataWidth Y) ≤ W.width)
    (wide : FitsTable (W.env 0).width D) :
    ∃ v k, Trace W x y p F X Y D s v k := by
  have le := le_advance F r m
  have room := (le_advance (advance F r m) r m).trans endpt
  obtain ⟨b, start, reg⟩ := enter_exact l (le.trans room) (dim_word hw) h.args
  have init (i : ℕ) (hi : 256 < i) (_ : i < F) := enter_high start.frame i hi
  obtain ⟨c, i, left⟩ := pass_exact l.mid l.pairs room reg
    (before_table l.mid init h.mid) (before_table l.pairs init h.pairs) hw wide
  have delta : c 232 = (y : ℤ) :=
    (pass_saved l.high left.path.frame _ (by decide) (by decide) (by decide)).trans
      ((start.frame _ (by decide)).trans h.args.delta)
  obtain ⟨d, swap, again, ptr⟩ := switch_exact l room (kept_le X) left.ptr left.count
    left.dim left.pairs delta left.next
  have prior (a : ℕ) (hi : 256 < a) (lt : a < F) : d a = s a :=
    (switch_high swap.frame a hi).trans ((pass_prior left.path.frame a hi lt).trans (init a hi lt))
  obtain ⟨v, j, right⟩ := pass_exact (l.delta.mono le) (l.pairs.mono le) endpt again
    (before_table l.delta prior h.delta) (before_table l.pairs prior h.pairs) hz wide
  have saved := pass_saved (l.high.trans_le le) right.path.frame
  have first : Dense F X D v :=
    left.dense.keep l.high fun a hi lt =>
      (pass_prior right.path.frame a hi lt).trans (switch_high swap.frame a hi)
  refine ⟨v, 6+(i+(7+j)), append_exact start
    (append_exact left.path (append_exact swap right.path)),
    Nat.add_le_add_left (Nat.add_le_add left.bound (Nat.add_le_add_left right.bound _)) _,
    ⟨first, right.dense, ?_, right.ptr, right.next, right.count, right.dim⟩,
    ⟨b, c, d, i, j, rfl, start, left, swap, right⟩⟩
  exact ⟨(saved _ (by decide) (by decide) (by decide)).trans ptr.count,
    (saved _ (by decide) (by decide) (by decide)).trans ptr.dest,
    (saved _ (by decide) (by decide) (by decide)).trans ptr.ids,
    (saved _ (by decide) (by decide) (by decide)).trans ptr.pos⟩

theorem run_in (l : Layout x y p F r m) (h : Input x y p F X Y D s)
    (endpt : finish F r m ≤ W.hi)
    (hw : DistinctRows.width r m (dataWidth X) ≤ W.width)
    (hz : DistinctRows.width r m (dataWidth Y) ≤ W.width)
    (wide : FitsTable (W.env 0).width D) :
    Runs W dualDedup s (ticks X Y) (writes x y F X Y) (Result F X Y D) := by
  obtain ⟨v, k, tr⟩ := exact_in l h endpt hw hz wide
  exact ⟨v, k, tr.path.steps, tr.bound, tr.result, tr.path.frame, tr.path.writes⟩

#print axioms append_exact
#print axioms pass_exact
#print axioms exact_in
#print axioms run_in

end CVPRelease.DualDedup
