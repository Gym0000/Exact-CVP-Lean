import ExactCVP.ReleasePickRowLeaf

/-! From the full leaf input to the reverse sampler, without any suffix hypothesis. -/

namespace CVPRelease.PickRow

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber CVPBase RationalChart
open CenterBits
open ScalarBounds (tapeBound)
open IntegerReverse (tapeBits)
variable {d r D k H Y : ℕ} {a : Bases} {W : Window} {m u : Memory} {x : Leaf d r D k}

/-- Besides the categorical ABI, supply the seven persistent reverse
registers and the actual chart and width words. These fields are independent
of the ticket outcome. Register 253 and all vector cells may be dirty. -/
structure Input (x : Leaf d r D k) (a : Bases) (m : Memory) : Prop extends Resident x.batch a m where
  rowPtr : m 249 = (a.rows : ℤ)
  qsPtr : m 252 = (a.qs : ℤ)
  stride : m 254 = (tapeBound x.w x.p : ℤ)
  prec : m 255 = (x.p : ℤ)
  rows : ∀ i : Fin k,
    let C := levelMatrix x.A x.M x.J
    let l := i.castLE x.hk
    WordsAt m (ReverseRAM.rowAt a.rows (15*d+r) k (i.val+1))
      (CenterRAM.rowWords (gsCoordinate C l x.t) (laterRow l (gsCoeff C l)))
  pairs : ∀ i : Fin k, WordsAt m (a.qs+2*i.val) (qw (levelWidthSq x.A x.M x.J x.hk x.V i))

theorem Input.row (h : Input x a m) (i : Fin k) :
    WordsAt m (ReverseRAM.rowAt a.rows (15*d+r) k (i.val+1)) (x.problem.rowWords i) := by
  rw [x.problem.row_eq]
  exact h.rows i

theorem Input.frame (h : Input x a m) (b : Separated x a)
    (f : SameOutside (writes a.vec (15*d+r) k) m u) : Input x a u := by
  have reg := descriptors b.vecHigh f
  have sub := suffix_subset a.vec (15*d+r) k
  refine ⟨h.toResident.frame (prefix_layout b 0) f, (reg 249 (by decide)).trans h.rowPtr,
    (reg 252 (by decide)).trans h.qsPtr, (reg 254 (by decide)).trans h.stride,
    (reg 255 (by decide)).trans h.prec, ?_, ?_⟩
  · intro i
    dsimp only
    intro j
    obtain ⟨lo,hi⟩ := ReverseRAM.row_range a.rows (15*d+r) i
    have hj : j.val < 2+2*(15*d+r) := j.isLt.trans_eq (CenterRAM.rowWords_length ..)
    exact (f _ (outside b.rowsHigh (b.rowsApart.mono_left sub) (by omega) (by omega))).trans
      (h.rows i j)
  · intro i j
    have hj : j.val < 2 := j.isLt
    exact (f _ (outside b.qsHigh (b.qsApart.mono_left sub) (by omega) (by omega))).trans
      (h.pairs i j)

/-- The categorical status, all old inputs and the exact next call coexist. -/
structure Handoff (x : Leaf d r D k) (a : Bases) (m : Memory) : Prop extends Result x.batch a m where
  input : Input x a m
  reverse : ReverseRAM.Input x.problem (x.reverse a) m

theorem handoff (h : Input x a m) (out : Result x.batch a m) : Handoff x a m :=
  ⟨out, h, ⟨⟨h.row, h.pairs, out.suffix, h.slice.back⟩, h.dim, h.rowPtr, h.vecPtr, h.cut,
    h.qsPtr, out.cursor, h.stride, h.prec⟩⟩

/-- Explicit ABI equalities for the index, separate flag, total, tape
pointer, suffix words and both views of one unchanged tagged tape. -/
theorem Handoff.exact (out : Handoff x a m) :
    let front := Scalar.front x.batch.first x.last x.tape
    let i := Suffix.drawIndex x.tab ⟨0,x.pos⟩ (r := x.p+2) front
    m 215 = (i.val : ℤ) ∧
    (decide (m 216 = 1), (m 215).toNat) =
      IntegerTable.drawStatus x.tab ⟨0,x.pos⟩ Fin.val (r := x.p+2) front ∧
    m 204 = (Suffix.total x.tab : ℤ) ∧
    m 253 = ((a.src + (x.nOrig^3+2) * Nat.clog 2 (Suffix.total x.tab) : ℕ) : ℤ) ∧
    (∀ j : Fin (15*d+r-k), m (a.vec+k+j.val) = x.xs.get i j) ∧
    Slice (a := x.batch.first) (b := x.last) m a.src x.tape ∧
    Pilot.B.Tagged m (m 253).toNat (List.ofFn (Scalar.back x.batch.first x.last x.tape)) := by
  intro front i
  refine ⟨out.index, out.toResult.status, out.saved, out.cursor, CenterRAM.coord_fields.mp out.suffix,
    out.input.slice, ?_⟩
  rw [out.cursor, Int.toNat_natCast]
  exact out.input.slice.back

theorem handoff_path (b : Separated x a) (hv : 0 < x.V) (hy : x.Small Y)
    {data : ℕ} (wide : prefixWidth x.xs.length x.p Y ≤ data) (h : Input x a m) :
    ∃ u, Ticket.Path (x.window a data) (writes a.vec (15*d+r) k) pickAndCopy m u
        x.batch.ticks (x.batch.reads a) ∧ Handoff x a u := by
  obtain ⟨u, path, out⟩ := prefix_path (prefix_layout b data) (x.prefix_bounds (W := x.window a data) hv hy wide)
    h.toResident
  exact ⟨u, path, handoff (h.frame b path.frame) out⟩

/-- The standalone prefix has no positivity or size assumptions on the
reverse chart fields. Those become necessary only when it is executed. -/
theorem runs (b : Separated x a) (hv : 0 < x.V) (hy : x.Small Y) (h : Input x a m) :
    Runs (x.window a (prefixWidth x.xs.length x.p Y)) pickAndCopy m x.cost
      (writes a.vec (15*d+r) k) (Handoff x a) := by
  obtain ⟨_, path, out⟩ := handoff_path b hv hy le_rfl h
  exact path.runs (ticks_le x.batch) out

end CVPRelease.PickRow
