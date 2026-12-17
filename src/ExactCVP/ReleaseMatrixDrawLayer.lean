import ExactCVP.ReleaseMatrixDrawCompose

open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm (Memory State Program run run_add bits addressBits)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber

namespace CVPRelease.MatrixDraw

/-- Parameters used only when immediately following the draw by a layer
initializer. The coefficients and paths are read from the caller's memory. -/
structure Batch where
  u : ℕ
  src : ℕ
  paths : ℕ
  N : ℕ

def source (a : Params) (b : Batch) (v : Memory) (M : a.Matrix) : LayerInit.Source :=
  ⟨a.d,a.m,a.j,b.u,fun i k => v (b.src+i.val*a.n+k.val),M,
   fun i => (v (b.paths+i.val)).toNat,b.src,a.raw,b.paths,a.next,b.N⟩

/-- Extra preconditions for the layer client alone. There is no preexisting
matrix, shear, scale, or coefficient bound in this interface. -/
structure Batch.Ready (b : Batch) (a : Params) (v : Memory) : Prop where
  count : v 103 = b.u
  src : v 104 = b.src
  paths : v 106 = b.paths
  groups : v 114 = b.N
  srcHigh : 256 < b.src
  pathsHigh : 256 < b.paths
  srcEnd : b.src+b.u*a.n ≤ a.p
  pathsEnd : b.paths+b.u ≤ a.p
  positive : 0 < b.N
  natural : ∀ i < b.u, 0 ≤ v (b.paths+i)

variable {a : Params} {b : Batch} {M : a.Matrix} {v y : Memory}
    {P : Program} {s z w : State} {ret : a.Matrix → State}

theorem Batch.Ready.valid (r : b.Ready a v) (high : 257 < a.p) (M : a.Matrix) :
    LayerInit.Valid (source a b v M) := by
  have grow : a.p ≤ a.next := by rw [a.next_eq]; omega
  have raw : 256 < a.raw := by unfold Params.raw Params.diag Params.square; omega
  exact ⟨r.srcHigh,raw,r.pathsHigh,r.srcEnd.trans grow,le_rfl,r.pathsEnd.trans grow,r.positive⟩

/-- Matrix field and free pointer are supplied directly to the layer
initializer. Its retained rows and paths may still overlap. -/
theorem Drawn.layer (h : Drawn a P s ret) (r : b.Ready a s.mem) (M : a.Matrix) :
    LayerInit.Valid (source a b s.mem M) ∧ LayerInit.MiddleHigh (source a b s.mem M) ∧
    LayerInit.Input (source a b s.mem M) (ret M).mem ∧ (ret M).mem 204 = s.mem 204 := by
  obtain ⟨w,out,e,rfl⟩ := h
  have high := e.high
  have ptr := (e.resident M).pointers
  have f := (e.returned (encode M)).2.2.2.1
  have keep := (e.returned (encode M)).2.2.2.2
  have free : 257 < a.next := by rw [a.next_eq]; omega
  refine ⟨r.valid high M,LayerInit.middle_high free,
    ⟨(keep.1 100 (by decide) (by decide)).trans e.input.dim,
     (keep.1 101 (by decide) (by decide)).trans e.input.cols,
     (keep.1 102 (by decide) (by decide)).trans e.input.level,
     (keep.1 103 (by decide) (by decide)).trans r.count,
     (keep.1 104 (by decide) (by decide)).trans r.src,ptr.matrix,
     (f 106 (by rw [mem_writes]; omega)).trans r.paths,ptr.free,
     (f 114 (by rw [mem_writes]; omega)).trans r.groups,
     ⟨?_,(e.resident M).raw,?_⟩⟩,f 204 (by rw [mem_writes]; omega)⟩
  · intro i k
    have bound := Edge.flat_bound (T := b.u) (d := a.n) i k
    have := r.srcHigh
    have := r.srcEnd
    exact keep.2.2.1 (b.src+i.val*a.n+k.val) (by omega) (by omega)
  · intro i
    have hi : i.val < b.u := i.isLt
    have := r.pathsHigh
    have := r.pathsEnd
    exact (keep.2.2.1 (b.paths+i.val) (by omega) (by omega)).trans
      (Int.toNat_of_nonneg (r.natural _ hi)).symm

/-- The saved representation is stable whenever its five descriptors and
the allocated interval are unchanged. -/
theorem Resident.frame (h : Resident a M v)
    (regs : ∀ q, q = 105 ∨ q = 113 ∨ (117 ≤ q ∧ q ≤ 119) → y q = v q)
    (data : ∀ q, a.p ≤ q → q < a.next → y q = v q) : Resident a M y := by
  have m : a.square = a.p+a.area := rfl
  have d : a.diag = a.square+a.cells := rfl
  have u : a.raw = a.diag+a.n := rfl
  have n : a.next = a.raw+a.area := rfl
  refine ⟨⟨(regs _ (by decide)).trans h.pointers.matrix,(regs _ (by decide)).trans h.pointers.free,
    (regs _ (by decide)).trans h.pointers.tape,(regs _ (by decide)).trans h.pointers.shear,
    (regs _ (by decide)).trans h.pointers.diagonal⟩,?_,?_,?_,?_⟩
  · intro i
    have hi : i.val < a.area := i.isLt
    exact (data _ (by omega) (by omega)).trans (h.tags i)
  · intro i k
    have hi : i.val*a.n+k.val < a.cells := Edge.flat_bound i k
    exact (data (a.square+i.val*a.n+k.val) (by omega) (by omega)).trans (h.matrix i k)
  · intro i
    have hi : i.val < a.n := i.isLt
    exact (data (a.diag+i.val) (by omega) (by omega)).trans (h.diagonal i)
  · intro i k
    have hi : i.val*a.m+k.val < a.area := Edge.flat_bound i k
    exact (data (a.raw+i.val*a.m+k.val) (by omega) (by omega)).trans (h.raw i k)

/-- At every prefix of either client the same matrix is still readable
via all of its descriptors, including the two copies of the binary block. -/
theorem layer_prefix {c t i : ℕ} {text : Text} {post : Memory → Prop}
    (high : 257 < a.p) (h : Resident a M w.mem)
    (path : LayerInit.Placed P w (source a b v M) c t text post z)
    (hi : i ≤ LayerInit.ticks b.u) {x : State} (hx : x ∈ (run P i w).support) :
    Resident a M x.mem := by
  have fr := (path.saved _ hi _ hx).1
  have ids : a.next ≤ (source a b v M).ids := by
    simp only [LayerInit.Source.ids,LayerInit.Source.table,source]
    omega
  have := a.next_eq
  apply h.frame
  · intro q hq
    apply fr
    rw [LayerInit.mem_writes]
    omega
  · intro q lo up
    apply fr
    rw [LayerInit.mem_writes]
    omega

end CVPRelease.MatrixDraw
