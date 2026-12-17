import ExactCVP.ReleaseRouteBatchRows

/-! # Write frame and the physical handoff -/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteBatch
open CVP CVP.BinaryFiber CVP.IntegerAveraging CVP.PairStream
open Edge (ExactRun)

variable {a : Batch} {m v : Mem} {t : a.Tape} {q : ℕ}

theorem mem_writes :
    q ∈ writes a ↔ q = 256 ∨ (20 ≤ q ∧ q < 30) ∨ q = 106 ∨ q = 113 ∨ q = 114 ∨
      (200 ≤ q ∧ q ≤ 206) ∨ q = 208 ∨ (a.p ≤ q ∧ q < a.free) := by
  simp only [writes, setupRegs, TapeRAM.tapeWrites, TapeRAM.descriptors, TapeRAM.writerRegs,
    decodeWrites, linkRegs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    RouteTape.mem_listWrites, mem_rg, Batch.free, Batch.marks, Batch.paths]
  omega

theorem high_frame (fr : SameOutside (writes a) m v) (high : 256 < q)
    (away : q < a.p ∨ a.free ≤ q) : v q = m q := by
  apply fr
  rw [mem_writes]
  omega

/-- All decoder inputs refer to the tape just filled by the writer. -/
structure Linked (a : Batch) (t : a.Tape) (v : Mem) : Prop where
  args : RouteTape.Args v a.p a.paths a.marks 0 a.l a.j a.u
  tape : TapeRAM.Resident v a.p t
  paths : v 106 = (a.paths : ℤ)
  free : v 113 = (a.free : ℤ)
  groups : v 114 = (a.N : ℤ)

structure Decoded (a : Batch) (t : a.Tape) (v : Mem) : Prop extends Linked a t v where
  columns : RouteTape.Decoded v a.p a.paths a.marks a.stride a.u (a.records t)

/-- Full interface to the next physical call. The extra columns include
the address returned for every zero-width mark. -/
structure Handoff (a : Batch) (t : a.Tape) (v : Mem) : Prop extends Decoded a t v where
  valid : LayerInit.Valid (a.source t)
  high : 258 ≤ (a.source t).p
  input : LayerInit.Input (a.source t) v
  quota : v 116 = (a.B : ℤ)

theorem Handoff.read (o : Handoff a t v) :
    readback v = (a.records t).map RouteWord.route := readback_eq o.input

theorem Handoff.get (o : Handoff a t v) (i : Fin a.u) :
    v (a.paths+i.val) = (a.route t i : ℤ) ∧
    v (a.marks+i.val) = ((a.p+a.stride*(a.u-1-i.val) : ℕ) : ℤ) :=
  o.columns.get i.val i.isLt

theorem Decoded.handoff (out : Decoded a t v) (h : Valid a) (e : Input a m)
    (fr : SameOutside (writes a) m v) : Handoff a t v := by
  have high := h.high
  have same (q : ℕ) (lo : 100 ≤ q) (hi : q ≤ 105 ∨ q = 116) : v q = m q := by
    apply fr
    rw [mem_writes]
    omega
  refine ⟨out,h.source t,h.free,⟨(same 100 (by decide) (by decide)).trans e.dim,
    (same 101 (by decide) (by decide)).trans e.cols,
    (same 102 (by decide) (by decide)).trans e.level,
    (same 103 (by decide) (by decide)).trans e.rows,
    (same 104 (by decide) (by decide)).trans e.src,
    (same 105 (by decide) (by decide)).trans e.mat,
    out.paths, out.free, out.groups, ⟨?_,?_,?_⟩⟩,(same 116 (by decide) (by decide)).trans e.quota⟩
  · change Edge.TableAt v a.src a.X
    intro i j
    have low := h.srcHigh
    have endPt := h.srcEnd
    have idx := Edge.flat_bound i j
    change i.val*a.n+j.val < a.u*a.n at idx
    exact (high_frame fr (q := a.src+i.val*a.n+j.val) (by omega) (.inl (by omega))).trans
      (e.coeff i j)
  · change ∀ (i : Fin (15*a.d)) (j : Fin a.m), v (a.mat+i.val*a.m+j.val) = (a.M i j).val
    intro i j
    have low := h.matHigh
    have endPt := h.matEnd
    have idx := Edge.flat_bound i j
    exact (high_frame fr (q := a.mat+i.val*a.m+j.val) (by omega) (.inl (by omega))).trans
      (e.matrix i j)
  · intro i
    exact (out.columns.get i.val i.isLt).1

theorem Linked.finish (r : Linked a t m) (h : Valid a)
    (fr : SameOutside (RouteTape.listWrites a.paths a.marks a.u) m v)
    (args : RouteTape.Args v a.p a.paths a.marks 0 a.l a.j a.u)
    (tags : TapeRAM.Resident v a.p t)
    (cols : RouteTape.Decoded v a.p a.paths a.marks a.stride a.u (a.records t)) :
    Decoded a t v := by
  have lo := h.layout.paths
  have hi := h.layout.marks
  have same (q : ℕ) (l : 100 ≤ q) (u : q ≤ 116) : v q = m q := by
    apply fr
    rw [RouteTape.mem_listWrites]
    omega
  exact ⟨⟨args,tags,(same 106 (by decide) (by decide)).trans r.paths,
    (same 113 (by decide) (by decide)).trans r.free,
    (same 114 (by decide) (by decide)).trans r.groups⟩,cols⟩

#print axioms high_frame
#print axioms Handoff.read
#print axioms Linked.finish
#print axioms writes
#print axioms mem_writes
#print axioms Decoded.handoff
#print axioms Handoff.get

end CVPRelease.RouteBatch
