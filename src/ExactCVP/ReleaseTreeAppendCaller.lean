import ExactCVP.ReleaseTreeAppendRates

/-! # Reusing caller storage and the forest concatenation invariant -/

namespace CVPRelease.TreeAppend

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open CVPRelease.Flow (Segment Exit)
open LeafBatch (Job Row Route)
open FlagImage (Stage)
open CVP.IntegerAveraging (Vec)
open TreeEdge (Args floorAddr)
open AppendRoots (cursor Controller)

variable {d r D c : ℕ} {J : Job d r D c} {a : Args} {P : Program} {s z : State}

variable {xs ys : List (Vec (15*d+r))} {left h f q : ℕ} {m v old : Memory}
    {x : Exit (List (Vec (15*d+r)))}

/-- Protect any earlier high cell outside the three writable intervals
below the marks. No ordering among the read-only arrays is needed. -/
theorem Kept.before (k : Kept J a xs h f m v) (hi : 256 < q) (lo : q < J.dst)
    (tape : q ∉ rg J.a.src J.q.reader.count) (tmp : q ∉ rg J.a.vec (15*d+r))
    (off : q ∉ rg (cursor a.acc xs) (h*(15*d+r))) : v q = m q := by
  apply k.frame
  intro hit
  rcases writes_high hi hit with edge | row
  · have stop : J.dst ≤ J.stop := Nat.le_add_right ..
    simp only [TreeEdge.writes,TreeEdge.markWrites,Finset.mem_sdiff,LeafBatch.area,
      J.ptr_zero,Finset.mem_union,Finset.mem_range,mem_rg] at edge tape tmp
    omega
  · exact off (mem_rg.mpr row)

theorem Kept.words {p : ℕ} {ws : List ℤ} (k : Kept J a xs h f m v)
    (hi : 256 < p) (lo : p+ws.length ≤ J.dst)
    (tape : Disjoint (rg J.a.src J.q.reader.count) (rg p ws.length))
    (tmp : Disjoint (rg J.a.vec (15*d+r)) (rg p ws.length))
    (off : Disjoint (rg (cursor a.acc xs) (h*(15*d+r))) (rg p ws.length))
    (data : WordsAt m p ws) : WordsAt v p ws := by
  intro i
  have cell : p+i.val ∈ rg p ws.length := mem_rg.mpr ⟨by omega,by omega⟩
  exact (k.before (by omega) (by omega) (Finset.disjoint_right.mp tape cell)
    (Finset.disjoint_right.mp tmp cell) (Finset.disjoint_right.mp off cell)).trans (data i)

/-- A common layout puts all input tables above the reservation. The
weaker entry theorem needs no disjointness from already consumed inputs. -/
def BelowInputs (J : Job d r D c) (a : Args) (xs : List (Vec (15*d+r))) : Prop :=
  let endPtr := cursor a.acc xs + a.B*(15*d+r)
  endPtr ≤ a.mat ∧ endPtr ≤ J.a.sums ∧ endPtr ≤ J.a.table ∧ endPtr ≤ J.a.rows ∧
    endPtr ≤ J.a.qs ∧ endPtr ≤ J.p

theorem Kept.sources (k : Kept J a xs h f m v) (b : J.Layout) (g : TreeEdge.Layout J a)
    (i : TreeEdge.Input J a m) (below : BelowInputs J a xs) (cap : h ≤ a.B) :
    LeafBatch.Sources J v ∧ TreeEdge.Raw J a v := by
  obtain ⟨mat,sums,table,rows,qs,shear⟩ := below
  have bound := Nat.mul_le_mul_right (15*d+r) cap
  have disj {p len : ℕ} (ge : cursor a.acc xs + a.B*(15*d+r) ≤ p) :
      Disjoint (rg (cursor a.acc xs) (h*(15*d+r))) (rg p len) :=
    apart_disjoint (.inl (by omega))
  have r := b.first.reader
  have src := i.leaf.sources
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro l
    have cell : J.a.sums+l.val ∈ rg J.a.sums J.q.xs.length :=
      mem_rg.mpr ⟨Nat.le_add_right ..,Nat.add_lt_add_left l.isLt _⟩
    have lo := b.sums
    have hi := r.sumsHigh
    have lt : l.val < J.q.xs.length := l.isLt
    exact (k.before (by omega) (by omega) (Finset.disjoint_right.mp b.first.sums cell)
      (Finset.disjoint_right.mp r.sumsApart cell)
      (Finset.disjoint_right.mp (disj sums) cell)).trans (src.sums l)
  · apply k.words r.tableHigh _ _ _ (disj table) src.records
    all_goals rw [PickRow.flat_length]
    exact b.records
    exact b.first.records
    exact r.tableApart
  · apply k.words r.rowsHigh _ _ _ (disj rows) src.rows
    all_goals rw [J.q.base.leaf.problem.rows_length]
    exact b.rows
    exact b.first.rows
    exact r.rowsApart
  · apply k.words r.qsHigh _ _ _ (disj qs) src.pairs
    all_goals rw [J.q.base.leaf.problem.widths_length]
    exact b.pairs
    exact b.first.pairs
    exact r.qsApart
  · apply k.words b.first.matrixHigh _ _ _ (disj shear) src.matrix
    all_goals rw [ShearRAM.matrix_length]
    exact b.matrix
    exact b.first.matrix
    exact b.first.matrixTmp
  · intro l j
    have := Edge.flat_bound l j
    have := g.high
    have := g.below
    exact (k.other _ (by omega) (by omega) (by omega)).trans (i.raw l j)

variable {cfg : ForestArgs.Args}

/-- The forest reservation supplies capacity before knowing any roots.
Only the physical word contents and the saved bank need survive to entry. -/
theorem reserve_of_concat (dim : cfg.l = 15*d+r)
    (prior : ForestArgs.Concat cfg old (dim.symm ▸ xs) (left+1) m)
    (base : a.acc = cfg.f) (cap : a.B = cfg.cap) (count : a.prior = xs.length)
    (pending : a.remaining = left+1) (high : 256 < cfg.f) (lo : cfg.frontier ≤ floorAddr J) :
    Reserve J a xs left m := by
  cases cfg with
  | mk n l e p i b f aux =>
    change l = 15*d+r at dim
    subst l
    have room := prior.fits.trans lo
    rw [ForestArgs.rowWords_length,Nat.succ_mul left,Nat.add_mul (left*_)] at room
    refine ⟨high.trans_eq base.symm,count,pending,?_,?_⟩
    · rw [cursor,base,cap]
      simp only at room ⊢
      omega
    · rw [base]
      exact prior.rows

/-- Restores the existing forest invariant with its remaining capacity
and its original high prefix, including at stride zero. -/
theorem Ret.concat (out : Ret J a xs left s ys z) (dim : cfg.l = 15*d+r)
    (prior : ForestArgs.Concat cfg old (dim.symm ▸ xs) (left+1) s.mem)
    (base : a.acc = cfg.f) (cap : a.B = cfg.cap) :
    ForestArgs.Concat cfg old (dim.symm ▸ (xs++ys)) left z.mem := by
  cases cfg with
  | mk n l e p i b f aux =>
    change l = 15*d+r at dim
    subst l
    have hi := out.controller.high.trans_eq base
    have bound := out.capacity.trans_eq cap
    apply prior.append (ys := ys) hi bound
    · intro q high low
      rw [ForestArgs.rowWords_length,← base] at low
      exact out.kept.earlier q high low
    · rw [ForestArgs.rowWords_length,← base]
      exact out.fresh
    · rw [out.controller.stored,List.length_append]
    · rw [← base]
      exact out.controller.ptr
    · exact out.controller.remaining

/-- Both deterministic ports have full library semantics at the same
memories as the stochastic call and its collector. -/
theorem Path.calls (p : Path J a xs left P s x) :
    ∃ v y w, Saved J a P s v ∧
      Runs (ScheduleRAM.window (RouteKeysRAM.Table.bitCount J.k)) (block (Transfers.ops save))
        s.mem 2 (Transfers.touched save) (fun u => u = v.mem) ∧
      PrefixIn (block (Transfers.ops save)) s.mem 2 (Transfers.touched save) ∧
      SameOutside (Transfers.touched save) s.mem v.mem ∧
      TreeEdge.Branch (inner J) a P v y ∧ y.value.output = x.value ∧
      Copy J a xs left x.value P y.state w ∧
      Published J a P w x.state ∧
      Runs (ScheduleRAM.window (publishWidth J a)) (block (Transfers.ops publish))
        w.mem 7 (Transfers.touched publish) (fun u => u = x.state.mem) ∧
      PrefixIn (block (Transfers.ops publish)) w.mem 7 (Transfers.touched publish) ∧
      SameOutside (Transfers.touched publish) w.mem x.state.mem ∧
      x.state.mem 113 = w.mem 115 ∧ w.mem 115 = y.state.mem 115 ∧
      x.ticks = 2+(y.ticks+(8*(x.value.length*(15*d+r))+13+7)) := by
  cases p with
  | @done v z y start edge last =>
    obtain ⟨w,copy,post⟩ := last.steps
    exact ⟨v,y,w,start,start.move.library,start.move.written,start.move.frame,edge,rfl,copy,
      post,post.move.library,post.move.written,post.move.frame,post.next.ptr.trans post.free,
      copy.free,by simp only [copy_formula]⟩

#print axioms Kept.before
#print axioms Kept.sources
#print axioms reserve_of_concat
#print axioms Ret.concat
#print axioms Path.calls
end CVPRelease.TreeAppend
