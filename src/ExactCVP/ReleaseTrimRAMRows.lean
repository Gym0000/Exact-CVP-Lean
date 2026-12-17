import ExactCVP.ReleaseTrimRAMIndex

/-! Row-major layout and frames. The payloads and scores may overlap
each other. Both are read-only. The two write regions are separate. -/
namespace CVPRelease.TrimRAM
open LinftySVP.Algorithm.Structured (SameOutside Op)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun)
open Split (IntTable)
open LinftySVP.Algorithm (Memory bits addressBits Program State run bits_add_bound bits_mul_bound bits_sub_bound)

variable {W : Window} {s y : Memory} {c : Params} {u w k : ℕ} {f : Fin u → ℤ}

variable {src dst n v : ℕ} {Z : IntTable u n} {is : List (Fin u)}

structure TableLayout (W : Window) (c : Params) (src dst u n w : ℕ)
    : Prop extends Layout W c u w where
  srcHigh : 258 ≤ src
  dstHigh : 258 ≤ dst
  srcEnd : src + u*n ≤ W.hi
  dstEnd : dst + u*n ≤ W.hi
  stride : n.size ≤ W.width
  sourceIDs : Disjoint (rg src (u*n)) (rg c.ids u)
  sourceOut : Disjoint (rg src (u*n)) (rg dst (u*n))
  scoreOut : Disjoint (rg c.scores u) (rg dst (u*n))
  idsOut : Disjoint (rg c.ids u) (rg dst (u*n))

structure Rows (src dst : ℕ) (Z : IntTable u n) (s : Memory) : Prop where
  stride : s 211 = (n : ℤ)
  source : s 214 = (src : ℤ)
  dest : s 218 = (dst : ℤ)
  data : TableAt s src Z

def copyRegs := rg 50 5 ∪ {256}
def gatherWrites (dst len : ℕ) := copyRegs ∪ rg dst len
def writes (c : Params) (dst u len : ℕ) := indexWrites c u ∪ gatherWrites dst len

theorem mem_copyRegs {i : ℕ} :
    i ∈ copyRegs ↔ (50 ≤ i ∧ i < 55) ∨ i = 256 := by
  simp only [copyRegs, Finset.mem_union, mem_rg, Finset.mem_singleton]

theorem mem_gatherWrites {i : ℕ} :
    i ∈ gatherWrites dst v ↔ ((50 ≤ i ∧ i < 55) ∨ i = 256) ∨
      (dst ≤ i ∧ i < dst + v) := by
  rw [gatherWrites, Finset.mem_union, mem_copyRegs, mem_rg]

theorem gather_mono (le : v ≤ k) : gatherWrites dst v ⊆ gatherWrites dst k := by
  intro i hi
  rw [mem_gatherWrites] at hi ⊢
  omega

theorem Rows.keep_index (h : Rows src dst Z s) (l : TableLayout W c src dst u n w)
    (fr : SameOutside (indexWrites c u) s y) : Rows src dst Z y := by
  have := l.idsHigh
  refine ⟨(fr 211 (by rw [mem_indexWrites]; omega)).trans h.stride,
    (fr 214 (by rw [mem_indexWrites]; omega)).trans h.source,
    (fr 218 (by rw [mem_indexWrites]; omega)).trans h.dest, ?_⟩
  intro i j
  have := l.srcHigh
  have free := Finset.disjoint_left.mp l.sourceIDs (Edge.row_mem src i j)
  rw [mem_rg] at free
  exact (fr (src+i.val*n+j.val) (by rw [mem_indexWrites]; omega)).trans (h.data i j)

theorem Rows.keep_copy (h : Rows src dst Z s) (l : TableLayout W c src dst u n w)
    (fr : SameOutside (gatherWrites dst (u*n)) s y) : Rows src dst Z y := by
  have := l.dstHigh
  refine ⟨(fr 211 (by rw [mem_gatherWrites]; omega)).trans h.stride,
    (fr 214 (by rw [mem_gatherWrites]; omega)).trans h.source,
    (fr 218 (by rw [mem_gatherWrites]; omega)).trans h.dest, ?_⟩
  intro i j
  have := l.srcHigh
  have free := Finset.disjoint_left.mp l.sourceOut (Edge.row_mem src i j)
  rw [mem_rg] at free
  exact (fr (src+i.val*n+j.val) (by rw [mem_gatherWrites]; omega)).trans (h.data i j)

theorem IDsAt.keep_copy (h : IDsAt s c.ids is) (l : TableLayout W c src dst u n w)
    (le : is.length ≤ u) (fr : SameOutside (gatherWrites dst (u*n)) s y) : IDsAt y c.ids is := by
  intro j hj
  have := l.idsHigh
  have mem : c.ids+j ∈ rg c.ids u := mem_rg.mpr (by omega)
  have free := Finset.disjoint_left.mp l.idsOut mem
  rw [mem_rg] at free
  exact (fr (c.ids+j) (by rw [mem_gatherWrites]; omega)).trans (h _ hj)

theorem Input.keep_copy (h : Input c f s) (l : TableLayout W c src dst u n w)
    (fr : SameOutside (gatherWrites dst (u*n)) s y) : Input c f y := by
  have := l.dstHigh
  have fixed (i : ℕ) (lo : 200 ≤ i) (hi : i ≤ 218) : y i = s i :=
    fr i (by rw [mem_gatherWrites]; omega)
  refine ⟨⟨(fixed 215 (by decide) (by decide)).trans h.resident.count,
    (fixed 216 (by decide) (by decide)).trans h.resident.base, ?_⟩,
    (fixed 200 (by decide) (by decide)).trans h.a, (fixed 201 (by decide) (by decide)).trans h.d,
    (fixed 202 (by decide) (by decide)).trans h.e, (fixed 203 (by decide) (by decide)).trans h.b,
    (fixed 204 (by decide) (by decide)).trans h.q, (fixed 217 (by decide) (by decide)).trans h.ids⟩
  intro i
  have := l.scoreHigh
  have mem : c.scores+i.val ∈ rg c.scores u := mem_rg.mpr (by omega)
  have free := Finset.disjoint_left.mp l.scoreOut mem
  rw [mem_rg] at free
  exact (fr (c.scores+i.val) (by rw [mem_gatherWrites]; omega)).trans (h.resident.data i)

theorem Indexed.keep_copy (h : Indexed c f s) (l : TableLayout W c src dst u n w)
    (fr : SameOutside (gatherWrites dst (u*n)) s y) (control : y ctl = 1) : Indexed c f y := by
  have := l.dstHigh
  have fixed (i : ℕ) (hi : i < 50 ∨ i = 220) : y i = s i :=
    fr i (by rw [mem_gatherWrites]; omega)
  exact ⟨⟨h.ready.input.keep_copy l fr, (fixed 220 (by decide)).trans h.ready.low,
    (fixed 20 (by decide)).trans h.ready.one, (fixed 22 (by decide)).trans h.ready.cap⟩,
    (fixed 41 (by decide)).trans h.count, h.raw.keep_copy l (seen_le ..) fr,
    h.ids.keep_copy l (selected_le ..) fr, (fixed 46 (by decide)).trans h.diff, control⟩

/-- The gather accepts any in-range list of at most u IDs. -/
structure CopyInput (c : Params) (src dst : ℕ) (Z : IntTable u n) (is : List (Fin u))
    (s : Memory) : Prop where
  rows : Rows src dst Z s
  le : is.length ≤ u
  ids : IDsAt s c.ids is
  one : s 20 = 1
  count : s 41 = (is.length : ℤ)
  base : s 217 = (c.ids : ℤ)

theorem CopyInput.keep (h : CopyInput c src dst Z is s) (l : TableLayout W c src dst u n w)
    (fr : SameOutside (gatherWrites dst (is.length*n)) s y) : CopyInput c src dst Z is y := by
  have := l.dstHigh
  have full := fr.mono (gather_mono (Nat.mul_le_mul_right n h.le))
  exact ⟨h.rows.keep_copy l full, h.le, h.ids.keep_copy l h.le full,
    (fr 20 (by rw [mem_gatherWrites]; omega)).trans h.one,
    (fr 41 (by rw [mem_gatherWrites]; omega)).trans h.count,
    (fr 217 (by rw [mem_gatherWrites]; omega)).trans h.base⟩

def payload (Z : IntTable u n) (is : List (Fin u)) (i : Fin (is.length*n)) : ℤ :=
  Z (is.get i.divNat) i.modNat

structure Copying (c : Params) (src dst : ℕ) (Z : IntTable u n) (is : List (Fin u))
    (k : ℕ) (s : Memory) : Prop where
  input : CopyInput c src dst Z is s
  size : s 50 = ((is.length*n : ℕ) : ℤ)
  rem : s 51 = (k : ℤ)
  written : ∀ i : Fin (is.length*n), i.val < is.length*n-k → s (dst+i.val) = payload Z is i

theorem Copying.control (h : Copying c src dst Z is k s) (l : TableLayout W c src dst u n w) :
    Copying c src dst Z is k (s.update ctl 1) := by
  have fr := (SameOutside.refl copyRegs s).update (by decide : ctl ∈ copyRegs) 1
  have := l.dstHigh
  exact ⟨h.input.keep l (fr.mono Finset.subset_union_left),
    by simp [Finsupp.update_apply, show ctl = 256 from rfl, h.size],
    by simp [Finsupp.update_apply, show ctl = 256 from rfl, h.rem],
    fun i lt => (fr (dst+i.val) (by rw [mem_copyRegs]; omega)).trans (h.written i lt)⟩

end CVPRelease.TrimRAM
