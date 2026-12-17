import ExactCVP.ReleaseLeafBatchFrame

/-! Charging the prologue and the in-place descriptor repairs. -/

namespace CVPRelease.LeafBatch

open LinftySVP.Algorithm (Memory bits addressBits State Program run space instructionCost run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open PickRow (Bases)
open EndLeaf (Request FreshLayout FreshInput FreshExecution freshWrites freshText)
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

variable {d r D c : ℕ}
variable {J : Job d r D c} {m u v : Memory} {i j : ℕ} {s z : State} {P : Program}

/-- Neither the initial save nor a control write needs any assumption
on the old contents of its destinations. -/
theorem input_keep (b : J.Layout) {dst : ℕ} (h : FreshInput J.q J.a J.p dst m)
    (fr : ∀ l, 200 ≤ l → l ≠ 256 → u l = m l) : FreshInput J.q J.a J.p dst u := by
  have low {l : ℕ} (lo : 200 ≤ l) (hi : l < 256) := fr l lo (by omega)
  have reg {l : ℕ} {xs : List ℤ} (lo : 200 ≤ l) (hi : l+xs.length ≤ 256)
      (a : WordsAt m l xs) : WordsAt u l xs :=
    fun x => (low (by omega) (by omega)).trans (a x)
  have keep {l : ℕ} (hi : 256 < l) (x : ℕ) := fr (l+x) (by omega) (by omega)
  have high {l : ℕ} {xs : List ℤ} (hi : 256 < l) (w : WordsAt m l xs) :
      WordsAt u l xs := fun x => (keep hi _).trans (w x)
  exact ⟨⟨(low (by decide) (by decide)).trans h.draw.base,
      (low (by decide) (by decide)).trans h.draw.len⟩,
    ⟨reg (by decide) (by simp) h.arrays.pick,(low (by decide) (by decide)).trans h.arrays.tablePtr,
      reg (by decide) (by simp) h.arrays.reverse,reg (by decide) (by simp) h.arrays.tail,
      fun x => (keep b.first.reader.sumsHigh _).trans (h.arrays.sums x),
      high b.first.reader.tableHigh h.arrays.records,high b.first.reader.rowsHigh h.arrays.rows,
      high b.first.reader.qsHigh h.arrays.pairs⟩,high b.first.matrixHigh h.matrix,
    (low (by decide) (by decide)).trans h.matPtr,(low (by decide) (by decide)).trans h.destPtr⟩

theorem Ready.control (a : Ready J i j m) (b : J.Layout) :
    Ready J i j (m.update ctl 1) := by
  refine ⟨a.total,a.saved.frame ?_,input_keep b a.input ?_⟩
  all_goals
    intro l lo hi
    rw [Finsupp.update_apply,ite_eq_right (show l ≠ ctl from (by change l ≠ 256; omega))]

theorem packed_input (q : Request d r D c) (k H Y pc : ℕ) (old : Memory) :
    let J := packed q k H Y pc
    ∃ m, J.Input m ∧ (∀ l : Fin q.reader.count, m (J.a.src+l.val) = old (J.a.src+l.val)) ∧
      (∀ l : Fin (15*d+r), m (J.a.vec+l.val) = old (J.a.vec+l.val)) ∧
      ∀ l, J.dst ≤ l → m l = old l := by
  intro J
  have b : J.Layout := packed_layout q k H Y pc
  obtain ⟨m,h,tape,tmp,out⟩ := EndLeaf.packed_fresh_input q old
  have keep (l : ℕ) (hi : 100 < l) : (m.update 100 k) l = m l := by
    rw [Finsupp.update_apply,ite_eq_right hi.ne']
  refine ⟨m.update 100 k,⟨by simp [J,packed],input_keep b h (fun l lo _ => keep l (by omega))⟩,
    fun x => (keep _ ?_).trans (tape x),fun x => (keep _ ?_).trans (tmp x),
    fun l hl => (keep l ?_).trans (out l hl)⟩
  · have := b.first.reader.srcHigh
    omega
  · have := b.first.reader.vecHigh
    omega
  · have := b.high
    omega

structure Fits (J : Job d r D c) : Prop where
  one : 1 ≤ (J.W.env 0).width
  dst : addressBits J.dst ≤ (J.W.env 0).width
  count : addressBits J.k ≤ (J.W.env 0).width
  src : addressBits J.a.src ≤ (J.W.env 0).width
  tape : addressBits J.q.reader.count ≤ (J.W.env 0).width
  sums : addressBits J.a.sums ≤ (J.W.env 0).width
  length : addressBits J.q.xs.length ≤ (J.W.env 0).width
  tries : addressBits (J.q.base.leaf.p+2) ≤ (J.W.env 0).width
  rows : addressBits J.a.rows ≤ (J.W.env 0).width
  cut : addressBits c ≤ (J.W.env 0).width
  rank : addressBits (15*d+r) ≤ (J.W.env 0).width

theorem Job.Layout.fits (b : J.Layout) : Fits J := by
  obtain ⟨stop,hk,dim,prec⟩ := J.room
  have dst : J.dst ≤ J.W.hi := (Nat.le_add_right ..).trans stop
  have tape := b.tape
  have sums := b.sums
  have rows := b.rows
  have room := b.room
  exact ⟨address_word (i := 1) (by omega),address_word dst,address_word hk,
    address_word (i := J.a.src) (by omega),address_word (i := J.q.reader.count) (by omega),
    address_word (i := J.a.sums) (by omega),address_word (i := J.q.xs.length) (by omega),
    address_word prec,address_word (i := J.a.rows) (by omega),address_word (J.q.hk.trans dim),
    address_word dim⟩

theorem save_exact (b : J.Layout) (h : J.Input m) :
    ∃ u, Edge.ExactRun J.W (block saveOps) m u 10 saveSet ∧ Ready J 0 J.k u := by
  have pick := h.leaf.arrays.pick
  have rev := h.leaf.arrays.reverse
  simp only [wordsAt_cons,wordsAt_nil,and_true] at pick rev
  obtain ⟨sums,len,tries,_⟩ := pick
  obtain ⟨_,row,_,cut,_⟩ := rev
  change m 211 = (J.q.xs.length : ℤ) at len
  change m 212 = ((J.q.base.leaf.p+2 : ℕ) : ℤ) at tries
  change m 249 = (J.a.rows : ℤ) at row
  change m 251 = (c : ℤ) at cut
  have safe : safeBlock J.W saveOps m := by
    have room := b.room
    obtain ⟨one,bd,bk,bs,bt,ba,bl,bp,br,bc,_⟩ := b.fits
    have bpz : bits ((J.q.base.leaf.p+2 : ℕ) : ℤ) ≤ (J.W.env 0).width := bp
    simp at bpz
    simp [saveOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,
      memoryAddresses,operands,Finsupp.update_apply,h.count,h.leaf.destPtr,
      h.leaf.draw.base,h.leaf.draw.len,sums,len,tries,row,cut]
    omega
  have written : writesIn saveSet saveOps m := by
    simp [saveOps,saveSet,writesIn,Named.Op.lower,writeAddress]
  have path := Edge.ExactRun.ofBlock saveOps safe written
  refine ⟨_,path,by omega,?_,?_⟩
  · constructor <;> simp [saveOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
      h.count,h.leaf.destPtr,h.leaf.draw.base,h.leaf.draw.len,sums,len,tries,row,cut]
  · rw [J.ptr_zero]
    exact input_keep b h.leaf fun l lo _ => path.frame l (by rw [saveSet,mem_rg]; omega)

theorem next_exact (b : J.Layout) (sum : i+(j+1) = J.k) (a : Saved J (j+1) m)
    (f : Fixed J m) (dst : m 219 = (J.ptr i : ℤ)) :
    ∃ u, Edge.ExactRun J.W (block nextOps) m u 11 nextSet ∧ Ready J (i+1) j u := by
  have safe : safeBlock J.W nextOps m := by
    have room := b.room
    obtain ⟨one,_,_,bs,bt,ba,bl,bp,br,bc,bn⟩ := b.fits
    have bi : addressBits (J.ptr i) ≤ (J.W.env 0).width :=
      address_word ((J.ptr_le (by omega : i ≤ J.k)).trans J.room.1)
    have bj : addressBits (j+1) ≤ (J.W.env 0).width :=
      address_word (i := j+1) ((show j+1 ≤ J.k by omega).trans J.room.2.1)
    have bpz : bits ((J.q.base.leaf.p+2 : ℕ) : ℤ) ≤ (J.W.env 0).width := bp
    have bnz : bits ((15*d+r : ℕ) : ℤ) ≤ (J.W.env 0).width := bn
    have bjz : bits ((j+1 : ℕ) : ℤ) ≤ (J.W.env 0).width := bj
    simp at bpz bnz bjz
    simp [nextOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,memoryAddresses,
      operands,Finsupp.update_apply,a.src,a.len,a.sums,a.children,a.tries,a.rows,a.cut,
      a.left,a.one,f.dim,dst]
    omega
  have written : writesIn nextSet nextOps m := by
    simp [nextOps,nextSet,writesIn,Named.Op.lower,writeAddress]
  have path := Edge.ExactRun.ofBlock nextOps safe written
  have g := f.frame b path.frame
  refine ⟨_,path,by omega,?_,⟨?_,⟨?_,g.table,?_,g.tail,g.sums,g.records,g.rows,g.pairs⟩,
    g.matrix,g.mat,?_⟩⟩
  · constructor <;> simp [nextOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
      a.one,a.left,a.count,a.base,a.src,a.len,a.sums,a.children,a.tries,a.rows,a.cut]
  · constructor <;> simp [nextOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
      a.one,a.src,a.len]
  · simp only [wordsAt_cons,wordsAt_nil,and_true]
    simp [nextOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,
      a.one,a.sums,a.children,a.tries,a.src,show J.q.base.leaf.xs = J.q.xs from rfl]
  · simp only [wordsAt_cons,wordsAt_nil,and_true]
    refine ⟨g.dim,?_,g.vec,?_,g.qs⟩ <;>
      simp [nextOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,a.one,a.rows,a.cut]
  · simp [nextOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,dst,f.dim,J.ptr_next]

#print axioms packed_input
#print axioms save_exact
#print axioms next_exact

end CVPRelease.LeafBatch
