import ExactCVP.ReleaseChunksRun

/-! Three successive calls can fill the three search tables in the same
memory. The calls share their direct work registers and use one block size.
The original tables may alias each other. -/

namespace CVPRelease.Chunks

open CVP.BlockSearch
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- Four static register names for one of the caller's descriptors.
Register 203 is shared for the block size. -/
structure Ports where
  src : Fin 256
  dst : Fin 256
  len : Fin 256
  idx : Fin 256
  high : 206 ≤ src.val ∧ 206 ≤ dst.val ∧ 206 ≤ len.val ∧ 206 ≤ idx.val

def firstPorts : Ports :=
  ⟨⟨206, by decide⟩, ⟨207, by decide⟩, ⟨208, by decide⟩, ⟨209, by decide⟩, by decide⟩

def secondPorts : Ports :=
  ⟨⟨210, by decide⟩, ⟨211, by decide⟩, ⟨212, by decide⟩, ⟨213, by decide⟩, by decide⟩

def thirdPorts : Ports :=
  ⟨⟨214, by decide⟩, ⟨215, by decide⟩, ⟨216, by decide⟩, ⟨217, by decide⟩, by decide⟩

/-- Five charged instructions prepare a call. No register change is implicit. -/
def selectOps (r : Ports) : Ops :=
  [.const ⟨20, by decide⟩ 1,
   .mul ⟨200, by decide⟩ r.src ⟨20, by decide⟩,
   .mul ⟨201, by decide⟩ r.dst ⟨20, by decide⟩,
   .mul ⟨202, by decide⟩ r.len ⟨20, by decide⟩,
   .mul ⟨204, by decide⟩ r.idx ⟨20, by decide⟩]

def selectedCopy (r : Ports) : Text := .seq (block (selectOps r)) copyText

def tripleText : Text := .seq (selectedCopy firstPorts)
  (.seq (selectedCopy secondPorts) (selectedCopy thirdPorts))

theorem tripleText_clean : coinFree (lowered tripleText) = true := rfl

theorem tripleText_size : (lowered tripleText).size = 66 := rfl

/-- A logical description of a source table and its scratch base.
Only register values and words in memory are provided to the program. -/
structure Table (T : ℕ) where
  n : ℕ
  pos : 0 < n
  word : Fin n → ℤ
  src : ℕ
  dst : ℕ

variable {T : ℕ} {w : Window} {m u : Memory}

namespace Table

abbrev Index (a : Table T) := Fin (blocks a.n T)

/-- The table arrays for this wrapper are above the register bank. -/
structure Space (a : Table T) (w : Window) : Prop where
  srcHigh : 256 < a.src
  dstHigh : 256 < a.dst
  srcEnd : a.src + a.n ≤ w.hi
  dstEnd : a.dst + T ≤ w.hi
  sep : apart a.src a.n a.dst T

theorem Space.layout {a : Table T} (h : Space a w) : Layout w a.src a.dst a.n T :=
  Layout.above h.srcHigh h.dstHigh h.srcEnd h.dstEnd h.sep

structure Input (a : Table T) (r : Ports) (i : a.Index) (m : Memory) : Prop where
  src : m r.src.val = (a.src : ℤ)
  dst : m r.dst.val = (a.dst : ℤ)
  len : m r.len.val = (a.n : ℤ)
  idx : m r.idx.val = (i.val : ℤ)
  size : m 203 = (T : ℤ)
  data : TableAt m a.src a.word

def Output (a : Table T) (i : a.Index) (m : Memory) :=
  TableAt m a.dst (chunk a.pos a.word i)

def writes (a : Table T) : Finset ℕ :=
  (rg 200 3 ∪ {204}) ∪ copyWrites a.dst T

theorem mem_writes {a : Table T} {p : ℕ} :
    p ∈ a.writes ↔ (200 ≤ p ∧ p < 203 ∨ p = 204) ∨
      (20 ≤ p ∧ p < 26 ∨ p = 256) ∨ a.dst ≤ p ∧ p < a.dst + T := by
  simp only [writes, Finset.mem_union, mem_rg, Finset.mem_singleton, mem_copyWrites]

variable {a c : Table T} {r : Ports} {i : a.Index}

theorem Input.keep (input : a.Input r i m) (space : a.Space w) (other : c.Space w)
    (sep : apart a.src a.n c.dst T) (fr : SameOutside c.writes m u) : a.Input r i u := by
  have hd := other.dstHigh
  have hs := space.srcHigh
  have keep (p : Fin 256) (lo : 206 ≤ p.val) : u p.val = m p.val :=
    fr _ (by rw [mem_writes]; omega)
  unfold apart at sep
  exact ⟨(keep _ r.high.1).trans input.src, (keep _ r.high.2.1).trans input.dst,
    (keep _ r.high.2.2.1).trans input.len, (keep _ r.high.2.2.2).trans input.idx,
    (fr 203 (by rw [mem_writes]; omega)).trans input.size,
    fun j => (fr _ (by rw [mem_writes]; omega)).trans (input.data j)⟩

theorem Output.keep (out : a.Output i m) (space : a.Space w)
    (sep : apart a.dst T c.dst T) (fr : SameOutside c.writes m u) : a.Output i u := by
  have hd := space.dstHigh
  unfold apart at sep
  exact fun j => (fr _ (by rw [mem_writes]; omega)).trans (out j)

theorem select_exact (hT : 0 < T) (space : a.Space w) (input : a.Input r i m) :
    ∃ v, Exact w (block (selectOps r)) m v 5 a.writes ∧
      Args v a.src a.dst a.n T i.val ∧ TableAt v a.src a.word := by
  have room := space.layout.room
  have sn := space.srcEnd
  have dt := space.dstEnd
  have hi := i.isLt.trans_le (block_count_bounds a.pos hT).2
  have ws : addressBits a.src ≤ (w.env 0).width := address_word (i := a.src) (by omega)
  have wd : addressBits a.dst ≤ (w.env 0).width := address_word (i := a.dst) (by omega)
  have wn : addressBits a.n ≤ (w.env 0).width := address_word (i := a.n) (by omega)
  have wi : addressBits i.val ≤ (w.env 0).width := address_word (i := i.val) (by omega)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have high := r.high
  have avoid (p : Fin 256) (hp : 206 ≤ p.val) :
      p.val ≠ 20 ∧ p.val ≠ 200 ∧ p.val ≠ 201 ∧ p.val ≠ 202 := by omega
  have p := avoid r.src high.1
  have q := avoid r.dst high.2.1
  have l := avoid r.len high.2.2.1
  have k := avoid r.idx high.2.2.2
  have safe : safeBlock w (selectOps r) m := by
    simp [selectOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, p, q, l, k, input.src, input.dst,
      input.len, input.idx, ws, wd, wn, wi, one]
    omega
  have written : writesIn a.writes (selectOps r) m := by
    simp [selectOps, writesIn, Named.Op.lower, Op.writeAddress, mem_writes]
  have path := Exact.ofBlock _ safe written
  refine ⟨_, path, ?_, ?_⟩
  · constructor <;> simp [selectOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      p, q, l, k, input.src, input.dst, input.len, input.idx, input.size]
  · intro j
    have highSrc := space.srcHigh
    have away := space.layout.source_outside j.isLt
    rw [mem_copyWrites] at away
    exact (path.frame _ (by rw [mem_writes]; omega)).trans (input.data j)

theorem selected_exact (hT : 0 < T) (space : a.Space w) (input : a.Input r i m)
    (width : FitsChunk w a.pos i a.word) :
    ∃ v, Exact w (selectedCopy r) m v (5 + copyTicks T) a.writes ∧ a.Output i v := by
  obtain ⟨u, select, args, data⟩ := select_exact hT space input
  obtain ⟨v, path, out⟩ := copy_exact a.pos hT i space.layout args data width
  exact ⟨v, select.seq (path.mono Finset.subset_union_right), out.data⟩

end Table

/-- Separation of the three output arrays from one another and from all
sources. Source-source separation is deliberately unnecessary. -/
structure TripleSpace (w : Window) (a b c : Table T) : Prop where
  first : a.Space w
  second : b.Space w
  third : c.Space w
  ab : apart a.dst T b.dst T
  ac : apart a.dst T c.dst T
  bc : apart b.dst T c.dst T
  srcAB : apart a.src a.n b.dst T
  srcAC : apart a.src a.n c.dst T
  srcBA : apart b.src b.n a.dst T
  srcBC : apart b.src b.n c.dst T
  srcCA : apart c.src c.n a.dst T
  srcCB : apart c.src c.n b.dst T

variable {a b c : Table T} {i : a.Index} {j : b.Index} {k : c.Index}

/-- The descriptor registers and all three source arrays remain usable. -/
structure TripleInput (a b c : Table T) (i : a.Index) (j : b.Index) (k : c.Index)
    (m : Memory) : Prop where
  first : a.Input firstPorts i m
  second : b.Input secondPorts j m
  third : c.Input thirdPorts k m

structure TripleOutput (a b c : Table T) (i : a.Index) (j : b.Index) (k : c.Index)
    (u : Memory) : Prop extends TripleInput a b c i j k u where
  x : a.Output i u
  y : b.Output j u
  z : c.Output k u

def tripleTicks (T : ℕ) := (5 + copyTicks T) + ((5 + copyTicks T) + (5 + copyTicks T))

theorem tripleTicks_rate (T : ℕ) :
    tripleTicks T = 33 * T + 36 ∧ tripleTicks T ≤ 36 * (T + 1) := by
  unfold tripleTicks copyTicks
  omega

theorem Exact.seqUnion {t r : Text} {v : Memory} {j k : ℕ} {E F : Finset ℕ}
    (p : Exact w t m u j E) (q : Exact w r u v k F) :
    Exact w (.seq t r) m v (j+k) (E ∪ F) :=
  ⟨p.steps.seq q.steps, p.frame.union_trans q.frame,
    prefixIn_seq p.steps p.writes q.writes⟩

theorem triple_exact (hT : 0 < T) (space : TripleSpace w a b c)
    (input : TripleInput a b c i j k m)
    (wa : FitsChunk w a.pos i a.word) (wb : FitsChunk w b.pos j b.word)
    (wc : FitsChunk w c.pos k c.word) :
    ∃ v, Exact w tripleText m v (tripleTicks T) (a.writes ∪ (b.writes ∪ c.writes)) ∧
      TripleOutput a b c i j k v := by
  have sa := space.first
  have sb := space.second
  have sc := space.third
  obtain ⟨u, pa, x⟩ := Table.selected_exact hT sa input.first wa
  have au := input.first.keep sa sa sa.sep pa.frame
  have bu := input.second.keep sb sa space.srcBA pa.frame
  have cu := input.third.keep sc sa space.srcCA pa.frame
  obtain ⟨v, pb, y⟩ := Table.selected_exact hT sb bu wb
  have av := au.keep sa sb space.srcAB pb.frame
  have bv := bu.keep sb sb sb.sep pb.frame
  have cv := cu.keep sc sb space.srcCB pb.frame
  obtain ⟨z, pc, last⟩ := Table.selected_exact hT sc cv wc
  exact ⟨z, pa.seqUnion (pb.seqUnion pc),
    ⟨av.keep sa sc space.srcAC pc.frame, bv.keep sb sc space.srcBC pc.frame,
      cv.keep sc sc sc.sep pc.frame⟩,
    (x.keep sa space.ab pb.frame).keep sa space.ac pc.frame, y.keep sb space.bc pc.frame, last⟩

/-- All three selected blocks are simultaneously present in the resulting
memory. The write prefix accounts for staging the descriptors on each call. -/
theorem triple_run (hT : 0 < T) (space : TripleSpace w a b c)
    (input : TripleInput a b c i j k m)
    (wa : FitsChunk w a.pos i a.word) (wb : FitsChunk w b.pos j b.word)
    (wc : FitsChunk w c.pos k c.word) :
    Runs w tripleText m (tripleTicks T) (a.writes ∪ (b.writes ∪ c.writes))
      (TripleOutput a b c i j k) := by
  obtain ⟨_, path, out⟩ := triple_exact hT space input wa wb wc
  exact path.runs out

end CVPRelease.Chunks
