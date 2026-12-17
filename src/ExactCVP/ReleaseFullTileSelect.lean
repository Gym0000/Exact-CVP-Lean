import ExactCVP.ReleaseFullTileAccess

/-! # Charged argument changes for all six calls

203 and 205 hold the side and stride throughout. The four remaining
arguments are read from the caller's descriptors or calculated pointers.
-/
namespace CVPRelease.FullTile

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Edge (ExactRun TableAt FitsTable RowAt)
open Split (IntTable)


/-- Static register numbers. No entry data are baked into the instructions. -/
structure Ports where
  left : Fin 256
  right : Fin 256
  count : Fin 256
  last : Fin 256
  valid : (100 ≤ left.val ∧ left.val < 125) ∧ (100 ≤ right.val ∧ right.val < 125) ∧
    (100 ≤ count.val ∧ count.val < 125) ∧ (100 ≤ last.val ∧ last.val < 125)

def selectOps (r : Ports) : Ops :=
  [.const ⟨20, by decide⟩ 0,
   .add ⟨200, by decide⟩ r.left ⟨20, by decide⟩,
   .add ⟨201, by decide⟩ r.right ⟨20, by decide⟩,
   .add ⟨202, by decide⟩ r.count ⟨20, by decide⟩,
   .add ⟨204, by decide⟩ r.last ⟨20, by decide⟩]

def padCall (r : Ports) : Text := .seq (block (selectOps r)) padText
def tileCall (r : Ports) : Text := .seq (block (selectOps r)) Edge.tileText

def padCallLog {a T d : ℕ} (p q : ℕ) (ha : 0 < a) (X : IntTable a d)
    (i : Fin (blocks a T)) : Edge.Log :=
  List.replicate 5 none ++ padLog p q ha X i

def tileCallLog {T d : ℕ} (p q out : ℕ) (X Y : IntTable T d) : Edge.Log :=
  List.replicate 5 none ++ Edge.tileLog p q out X Y

theorem padCallLog_length {a T d : ℕ} (p q : ℕ) (ha : 0 < a) (X : IntTable a d)
    (i : Fin (blocks a T)) : (padCallLog p q ha X i).length = 5+padTicks T d := by
  rw [padCallLog,List.length_append,List.length_replicate,padLog_length]

theorem tileCallLog_length {T d : ℕ} (p q out : ℕ) (X Y : IntTable T d) :
    (tileCallLog p q out X Y).length = 5+Edge.tileTicks T d := by
  rw [tileCallLog,List.length_append,List.length_replicate,Edge.tileLog_length]

theorem select_accesses (r : Ports) (m : Memory) :
    Edge.Observed (block (selectOps r)) m (List.replicate 5 none) :=
  Edge.Observed.ops _ (by simp [selectOps,Named.Op.lower]) rfl

def selectWrites := insert 20 (rg 200 3 ∪ {204})
def changes (q n : ℕ) := selectWrites ∪ region q n

theorem mem_selectWrites {z : ℕ} :
    z ∈ selectWrites ↔ z = 20 ∨ (200 ≤ z ∧ z < 203) ∨ z = 204 := by
  simp only [selectWrites, Finset.mem_insert, Finset.mem_union, mem_rg, Finset.mem_singleton]

theorem mem_changes {z q n : ℕ} :
    z ∈ changes q n ↔ ((20 ≤ z ∧ z < 30) ∨ z = 256) ∨ (200 ≤ z ∧ z < 203) ∨
      z = 204 ∨ q ≤ z ∧ z < q+n := by
  rw [changes,Finset.mem_union,mem_selectWrites,mem_region]
  omega

structure Selected (r : Ports) (p q a k : ℕ) (m : Memory) : Prop where
  left : m r.left.val = (p : ℤ)
  right : m r.right.val = (q : ℤ)
  count : m r.count.val = (a : ℤ)
  last : m r.last.val = (k : ℤ)

variable {m u : Memory} {W : Window} {p q a k T d w out n : ℕ} {r : Ports}

theorem select_exact (room : 256 < W.hi) (hp : p ≤ W.hi) (hq : q ≤ W.hi)
    (ha : a ≤ W.hi) (hk : k ≤ W.hi) (sel : Selected r p q a k m)
    (side : m 203 = (T : ℤ)) :
    ∃ u, ExactRun W (block (selectOps r)) m u 5 selectWrites ∧ Chunks.Args u p q a T k := by
  have wp : addressBits p ≤ (W.env 0).width := address_word hp
  have wq : addressBits q ≤ (W.env 0).width := address_word hq
  have wa : addressBits a ≤ (W.env 0).width := address_word ha
  have wk : addressBits k ≤ (W.env 0).width := address_word hk
  have wz : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have avoid (i : Fin 256) (hi : 100 ≤ i.val ∧ i.val < 125) :
      i.val ≠ 20 ∧ i.val ≠ 200 ∧ i.val ≠ 201 ∧ i.val ≠ 202 := by omega
  have l := avoid r.left r.valid.1
  have s := avoid r.right r.valid.2.1
  have c := avoid r.count r.valid.2.2.1
  have b := avoid r.last r.valid.2.2.2
  have safe : safeBlock W (selectOps r) m := by
    simp [selectOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval, operands,
      memoryAddresses, Finsupp.update_apply, l, s, c, b, sel.left, sel.right, sel.count,
      sel.last, wp, wq, wa, wk, wz]
    omega
  have writes : writesIn selectWrites (selectOps r) m := by
    simp [selectOps, writesIn, Named.Op.lower, Op.writeAddress, mem_selectWrites]
  refine ⟨_,ExactRun.ofBlock _ safe writes,?_⟩
  constructor <;> simp [selectOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
    l, s, c, b, sel.left, sel.right, sel.count, sel.last, side]

theorem table_select {X : IntTable a d} (h : TableAt m p X) (hp : 256 < p)
    (fr : SameOutside selectWrites m u) : TableAt u p X :=
  fun i j => (fr _ (by rw [mem_selectWrites]; omega)).trans (h i j)

theorem table_keep {X : IntTable a d} (h : TableAt m p X) (hp : 256 < p)
    (sep : p+a*d ≤ q) (fr : SameOutside (changes q n) m u) : TableAt u p X := by
  intro i j
  have := Edge.flat_bound i j
  exact (fr _ (by rw [mem_changes]; omega)).trans (h i j)

/-- Consecutive calls reuse precisely the same low registers. -/
theorem join {v : Memory} {t b : Text} {j l : ℕ}
    (first : ExactRun W t m u j (changes p a))
    (next : ExactRun W b u v l (changes (p+a) n)) :
    ExactRun W (.seq t b) m v (j+l) (changes p (a+n)) := by
  apply ExactRun.seq
  · apply first.enlarge
    intro z hz
    rw [mem_changes] at hz ⊢
    omega
  · apply next.enlarge
    intro z hz
    rw [mem_changes] at hz ⊢
    omega

theorem padCall_exact {i : Fin (blocks a T)} {X : IntTable a d}
    (ha : 0 < a) (ht : 0 < T) (lay : Space W p q a T d)
    (sel : Selected r p q a i.val m) (side : m 203 = (T : ℤ)) (dim : m 205 = (d : ℤ))
    (data : TableAt m p X) (wide : FitsTable (W.env 0).width X) :
    ∃ u, ExactRun W (padCall r) m u (5+padTicks T d) (changes q (T*d)) ∧
      TableAt u q (X ∘ Split.index ha i) ∧ Edge.Observed (padCall r) m (padCallLog p q ha X i) := by
  have sep := lay.sep
  have endQ := lay.upper
  have hi := (i.isLt.trans_le (Chunks.block_count_bounds ha ht).2).le.trans lay.len
  obtain ⟨v,start,args⟩ := select_exact lay.room (by omega) (by omega) lay.len hi sel side
  have input : PadInput p q X i v :=
    ⟨args,(start.frame _ (by rw [mem_selectWrites]; omega)).trans dim,
      table_select data lay.high start.frame⟩
  obtain ⟨u,path,done⟩ := pad_exact ha ht lay input wide
  exact ⟨u,(start.enlarge Finset.subset_union_left).seq (path.enlarge Finset.subset_union_right),
    done,(select_accesses r m).seq start rfl (pad_accesses ha ht lay input wide)⟩

theorem tileCall_exact {X Y : IntTable T d} (lay : Edge.TileLayout W p q out T d)
    (sel : Selected r p q d out m) (side : m 203 = (T : ℤ))
    (xs : TableAt m p X) (ys : TableAt m q Y)
    (hx : FitsTable w X) (hy : FitsTable w Y) (ht : 0 < T) (width : 2*w ≤ W.width) :
    ∃ u, ExactRun W (tileCall r) m u (5+Edge.tileTicks T d) (changes out (T*T)) ∧
      TableAt u out (Edge.scores X Y) ∧
      Edge.Observed (tileCall r) m (tileCallLog p q out X Y) := by
  have ep := lay.pEnd
  have eq := lay.qEnd
  have eo := lay.outEnd
  obtain ⟨v,start,args⟩ := select_exact lay.room (by omega) (by omega) (lay.dim_bound ht)
    (by omega) sel side
  have input : Edge.TileInput p q out X Y v :=
    ⟨⟨args.source,args.target,args.length,args.size,args.index⟩,
      table_select xs lay.pHigh start.frame,table_select ys lay.qHigh start.frame⟩
  obtain ⟨u,path,done⟩ := Edge.tile_exact lay input hx hy (Edge.accWidth_fits (lay.dim_bound ht) width)
  exact ⟨u,(start.enlarge Finset.subset_union_left).seq
    (path.enlarge Finset.subset_union_right),done.matrix,(select_accesses r m).seq start rfl
      (Edge.tile_accesses lay input hx hy (Edge.accWidth_fits (lay.dim_bound ht) width))⟩

#print axioms selectOps
#print axioms padCall_exact
#print axioms tileCall_exact

end CVPRelease.FullTile
