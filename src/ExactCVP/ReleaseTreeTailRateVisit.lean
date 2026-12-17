import ExactCVP.ReleaseTreeTailRatePlaced

/-!
# A charged visit with no condition on the unallocated region

The invariant compares the unallocated suffix with the caller's memory.
This lets the loop keep arbitrary data there, even between successive
head invocations. The argument uses the existing head and collector images.
-/

namespace CVPRelease.TreeTailRate

open LinftySVP.Algorithm (Memory State Program)
open RSA.RAM.Lib (WordsAt)
open ForestLoop (Batch cursor Header Frame)
open FreshForest (Ports Shared args job edge reserve Out code prepareTime tailPrice amount bound)
open TreeHead (Entry Durable Fit)
open EndLeaf (Request)
open CVP.BinaryFiber (Maps)
open FlagImage (Stage)

/-- Invariant at a physical PC. Only the completed prefix of the reserved
output is read. The high suffix agrees with the original memory. -/
structure Running (t : Batch) (old : Memory) (step pc left : ℕ) (xs : List t.Row)
    (s : State) : Prop where
  pc_eq : s.pc = pc
  live : s.halted = false
  high : 265 ≤ t.base
  header : Header t (cursor s) s.mem
  control : AppendRoots.Controller t.base left xs s.mem
  frame : Frame t old s.mem
  tail : ∀ i, cursor s ≤ i → s.mem i = old i
  count : left ≤ t.count
  room : xs.length + left*t.cap ≤ t.slots
  low : t.start ≤ cursor s
  top : cursor s ≤ t.start + (t.count-left)*step

variable {D c left step pc : ℕ} {t : Batch} {q : Request t.d t.r D c}
    {mode : Bool} {p : Ports} {old : Memory} {xs ys : List t.Row} {s v z : State}
    {M : Maps (15*t.d) t.r} {P : Program}

theorem Running.base (h : Running t old step pc left xs s) : t.base ≤ cursor s :=
  (Nat.le_add_right ..).trans h.low

theorem Running.upper (h : Running t old step pc left xs s) : cursor s ≤ t.last step :=
  h.top.trans (Nat.add_le_add_left (Nat.mul_le_mul_right step (Nat.sub_le ..)) _)

theorem Running.box (h : Running t old (reserve t q) pc left xs s) :
    InBox t q (cursor s) xs.length left :=
  ⟨h.upper,Nat.le_of_add_right_le h.room,h.count⟩

theorem Running.words {i : ℕ} {ws : List ℤ}
    (h : Running t old step pc left xs s) (hi : 256 < i)
    (endAt : i+ws.length ≤ t.base) (data : WordsAt old i ws) : WordsAt s.mem i ws := by
  intro j
  have := j.isLt
  exact (h.frame.old _ (by omega) (by omega)).trans (data j)

/-- The earlier arrays are obtained from the preserved frame. The controller
and the cursor come from the last publication, or the initializer. -/
theorem Running.prepare (h : Running t old step pc left xs s) (src : Shared mode t p q old)
    (site : Guest.Placed P s.pc (FreshForest.pre mode s.pc)) :
    let a := args t p (cursor s) xs.length left
    ∃ μ, Stage P s (prepareTime (t := t) mode a q s.pc)
      (CVP.Poisson.uniform (Maps (15*t.d) t.r)) (Out mode t a q s) μ := by
  intro a
  have low := h.base
  have pos := h.high.trans low
  have f := src.fit
  have fit : Fit a q := ⟨pos,f.sumsHigh,f.tableHigh,f.rowsHigh,f.qsHigh,
    f.sums.trans low,f.records.trans low,f.rows.trans low,f.pairs.trans low⟩
  have r := src.regs.keep (u := s.mem) (fun i lo hi => h.frame.fixed i (by omega) (by omega))
  have reg : Durable a q s.mem :=
    ⟨r.children,r.sums,r.table,r.rank,r.orig,r.rows,r.cut,r.pairs,r.stride⟩
  have z := h.header
  have e : Entry a q s.mem := by
    refine ⟨⟨⟨z.dim,z.cols,z.level,z.free⟩,z.arrivals,z.limit,h.control.stored,h.control.ptr,
      h.control.remaining⟩,reg,fit,⟨src.valid.level,src.valid.full,src.valid.positive,
      src.valid.original⟩,h.words f.sumsHigh ?_ src.sums,h.words f.tableHigh ?_ src.records,
      h.words f.qsHigh ?_ src.pairs⟩
    · rw [LeafPorts.cumulative,RSA.RAM.Lib.vw,List.length_ofFn]; exact f.sums
    · rw [PickRow.flat_length]; exact f.records
    · rw [q.base.leaf.problem.widths_length]; exact f.pairs
  apply FreshForest.prepared e pos _ h.live site
  have chart := src.chart
  unfold FreshForest.Chart at chart
  split at chart
  · rename_i yes
    rw [ite_eq_left yes]
    have room : p.rows + c*t.n + c ≤ t.base := chart.room
    have hi : 256 < p.rows := (by decide : 256 < 257).trans chart.high
    refine ⟨chart.high,chart.room.trans low,h.words hi ?_ chart.lines,
      h.words (hi.trans_le (Nat.le_add_right ..)) ?_ chart.targets⟩
    · rw [ShearRAM.matrix_length]; exact Nat.le_of_add_right_le room
    · rw [RSA.RAM.Lib.vw,List.length_ofFn]; exact room
  · rename_i no
    rw [ite_eq_right no]
    exact ⟨chart.1.trans low,h.words f.rowsHigh
      (by rw [q.base.leaf.problem.rows_length]; exact chart.1) chart.2.1,chart.2.2⟩

theorem Running.reserved (h : Running t old step pc (left+1) xs s)
    (out : Out mode t (args t p (cursor s) xs.length (left+1)) q s M v) :
    let a := args t p (cursor s) xs.length (left+1)
    TreeAppend.Reserve (job mode t a q s.pc M) (edge t a) xs left v.mem := by
  intro a
  have capacity : xs.length+t.cap ≤ t.slots := by
    have room := h.room
    rw [Nat.succ_mul] at room
    omega
  have fits : t.base + xs.length*t.n + t.cap*t.n ≤ cursor s := by
    rw [Nat.add_assoc,← Nat.add_mul]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ capacity) _).trans h.low
  refine ⟨h.control.high,rfl,rfl,?_,?_⟩
  · rw [FreshForest.floorEq]
    exact fits.trans ((TreeHead.Cached.grow a t.d t.r).trans (FreshForest.free_bounds mode t a c).1)
  · intro i
    have idx := i.isLt.trans_eq (AppendRoots.cw_size xs)
    have hi := h.high
    change v.mem (t.base+i.val) = _
    exact (out.earlier _ (by omega) (show t.base+i.val < cursor s by omega)).trans (h.control.words i)

/-- The output pointer advances by at most one reservation. The volume
of later allocations is measured from this new pointer. -/
theorem Running.append (h : Running t old (reserve t q) pc (left+1) xs s)
    (out : Out mode t (args t p (cursor s) xs.length (left+1)) q s M v)
    (ret : TailPost (job mode t (args t p (cursor s) xs.length (left+1)) q s.pc M)
      (edge t (args t p (cursor s) xs.length (left+1))) xs left v ys z) :
    Running t old (reserve t q) (s.pc+(code mode s.pc).length) left (xs++ys) z := by
  let a := args t p (cursor s) xs.length (left+1)
  have hi : (job mode t a q s.pc M).dst ≤ cursor z := (Nat.le_add_right ..).trans ret.low
  rw [FreshForest.dest_eq] at hi
  have room : (FreshForest.tables mode t a c).free ≤ cursor z := by omega
  have up : cursor s ≤ cursor z := (TreeHead.Cached.grow a t.d t.r).trans
    ((FreshForest.free_bounds mode t a c).1.trans room)
  have bound := ret.high.trans (ceiling_le mode t q p s.pc (cursor s) xs.length (left+1) M)
  have nxt := ret.next
  refine ⟨by rw [ret.pc,out.pc,FreshForest.length,Nat.add_assoc],ret.live,h.high,
    ⟨nxt.dim,nxt.cols,nxt.level,nxt.arrivals,nxt.cap,ret.ptr⟩,ret.control,⟨?_,?_⟩,?_,
    (Nat.le_succ _).trans h.count,?_,h.low.trans up,?_⟩
  · intro i lo lt
    exact (ret.kept.bank i (by omega) (by omega) (by omega)).trans
      ((out.rest i lo lt).trans (h.frame.fixed i lo lt))
  · intro i high below
    have before : t.base ≤ AppendRoots.cursor (edge t a).acc xs := Nat.le_add_right ..
    exact (ret.kept.earlier i high (below.trans_le before)).trans
      ((out.earlier i high (below.trans_le h.base)).trans (h.frame.old i high below))
  · intro i late
    exact (ret.kept.tail i late).trans ((out.tail i (room.trans late)).trans (h.tail i (up.trans late)))
  · have avail := h.room
    rw [Nat.succ_mul] at avail
    have len : ys.length ≤ t.cap := ret.capacity
    rw [List.length_append]; omega
  · have eq : t.count-left = t.count-(left+1)+1 := by have := h.count; omega
    rw [eq,Nat.succ_mul,← Nat.add_assoc]
    exact bound.trans (Nat.add_le_add_right h.top _)

theorem Running.collect (h : Running t old (reserve t q) pc (left+1) xs s)
    (out : Out mode t (args t p (cursor s) xs.length (left+1)) q s M v)
    (site : Guest.Placed P v.pc (TreeAppend.image v.pc)) :
    let a := args t p (cursor s) xs.length (left+1)
    ∃ μ, Stage P v (tailPrice mode t q a s.pc) (FreshForest.given t q M)
      (fun ys => Running t old (reserve t q) (s.pc+(code mode s.pc).length) left (xs++ys)) μ := by
  intro a
  have pos : 265 ≤ a.p := h.high.trans h.base
  have jp : v.pc = (job mode t a q s.pc M).pc := by
    rw [out.pc,job,LeafPorts.job,Nat.add_assoc]
  obtain ⟨μ,_,stage⟩ := tail_stage out.valid (FreshForest.space pos) out.entry
    (h.reserved out) jp out.live site
  have cost : TreeAppend.budget (job mode t a q s.pc M) (edge t a) ≤ tailPrice mode t q a s.pc :=
    Finset.le_sup (f := fun N => TreeAppend.budget (job mode t a q s.pc N) (edge t a))
      (Finset.mem_univ M)
  have paid := SearchFork.weaken stage cost
  exact ⟨μ,paid.segment,paid.law,fun y hy =>
    ⟨h.append out (paid.post y hy).1,(paid.post y hy).2⟩⟩

theorem Running.body (h : Running t old (reserve t q) pc (left+1) xs s)
    (src : Shared mode t p q old) (site : Guest.Placed P pc (code mode pc)) :
    ∃ μ, Stage P s (bound mode t q p pc) (FreshForest.law t q)
      (fun ys => Running t old (reserve t q) (pc+(code mode pc).length) left (xs++ys)) μ := by
  rw [← h.pc_eq] at site ⊢
  unfold FreshForest.code at site
  obtain ⟨_,head⟩ := h.prepare src (Compile.placed_left site)
  have rest := Compile.placed_right site
  rw [FreshForest.pre_length] at rest
  have all : ∃ μ, Stage P s (amount mode t q p s.pc (cursor s) xs.length (left+1))
      (FreshForest.law t q)
      (fun ys => Running t old (reserve t q) (s.pc+(code mode s.pc).length) left (xs++ys)) μ := by
    refine head.follow (FreshForest.given t q) ?_
    intro y _ out
    exact h.collect out (by rw [out.pc]; exact rest)
  obtain ⟨μ,stage⟩ := all
  exact ⟨μ,SearchFork.weaken stage (bound_le_iff.mp le_rfl _ _ _ h.box)⟩

#print axioms Running.prepare
#print axioms Running.reserved
#print axioms Running.append
#print axioms Running.body

end CVPRelease.TreeTailRate
