import ExactCVP.ReleaseEmitPairsRoute

/-! # One hit at its actual chronological index -/

namespace CVPRelease.EmitPairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.IntegerAveraging Chronology
open Edge (Log Observed ExactRun loopLog)
open Chunks (Access blockLog indirect)

variable {W : Window} {m v : Mem} {p : Bases} {u n h w b D : ℕ}
    {X : Fin u → Vec n} {R : Fin u → ℕ} {hs : List (Hit u)}

/-- A whole hit occupies exactly one route slot and one row of stride n. -/
structure Written (p : Bases) (X : Fin u → Vec n) (R : Fin u → ℕ) (D i : ℕ)
    (t : Hit u) (m : Mem) : Prop where
  coeff : Edge.RowAt m (p.outX+i*n) (pair X t)
  path : m (p.outR+i) = (route R D t : ℤ)

theorem low_sub {S : Finset ℕ} (p : Bases) (n i : ℕ) (h : S ⊆ loopRegs) :
    S ⊆ hitWrites p n i := h.trans Finset.subset_union_left

theorem route_sub (p : Bases) (n i : ℕ) :
    insert (p.outR+i) {26,29} ⊆ hitWrites p n i :=
  Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
    (low_sub p n i (by decide))

theorem Layout.route_free (lay : Layout W p u n h) (i : Fin h) :
    p.outR+i.val ∉ rowWrites (p.outX+i.val*n) n := by
  have high := lay.outRHigh
  rw [rowWrites, Finset.mem_union, mem_inner]
  exact not_or.mpr ⟨by omega, fun hr =>
    Finset.disjoint_left.mp lay.dest (out_row p n i hr) (out_route p i)⟩

/-- Forward hit i = h-(k+1). The smaller frame on this execution is
essential for retaining all earlier emissions, even with repeated IDs. -/
theorem body_exact (lay : Layout W p u n hs.length) (data : Input p X R hs D m)
    (fit : Widths w b X R) (wide : payload w b D ≤ W.width)
    (c : Constants m) (k : Fin hs.length) (count : m 23 = ((k.val+1 : ℕ) : ℤ)) :
    ∃ v, Trace W body m v (bodyTicks n) (hitWrites p n (forward k).val)
        (bodyLog p X R hs D k) ∧ v 23 = (k.val : ℤ) ∧
      Written p X R D (forward k).val (hs.get (forward k)) v := by
  let i := forward k
  let t := hs.get i
  have high := lay.hitsHigh
  have last := lay.hitsEnd
  have outHigh := lay.outRHigh
  have rowHigh := lay.outXHigh
  obtain ⟨wx, wr, wd⟩ := budget wide
  have sub := hit_sub p n i
  have full := sub.trans loop_sub
  obtain ⟨s, loc, next, idx, ptr⟩ := locate_exact lay data.args c k count
  have start := loc.enlarge (low_sub p n i (by decide))
  have ds := data.keep lay (start.frame.mono full)
  obtain ⟨a, get, trig, left, right⟩ :=
    fetch_exact (q := p.hits+3*i.val) (by omega) (by omega : p.hits+3*i.val+3 ≤ W.hi)
      lay.ids ((loc.frame 20 (by decide)).trans c.one) ptr (ds.read i)
  have read := get.enlarge (low_sub p n i (by decide))
  have fr := start.frame.trans read.frame
  have da := data.keep lay (fr.mono full)
  have ai : a 24 = (i.val : ℤ) := (get.frame 24 (by decide)).trans idx
  obtain ⟨d, put, word⟩ := route_exact lay da.args i t.1 ai trig (da.paths t.1)
    ((fit.path t.1).trans wr) wd
  have posted := put.enlarge (route_sub p n i.val)
  have fd := fr.trans posted.frame
  have dd := data.keep lay (fd.mono full)
  have cd := c.keep lay (fd.mono sub)
  have keep (r : ℕ) (hr : r = 23 ∨ r = 24 ∨ r = 27 ∨ r = 28) : d r = a r :=
    put.frame r (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
  obtain ⟨e, prep, args, dim⟩ := base_exact lay dd.args cd i t.2.1 t.2.2
    ((keep 24 (by decide)).trans ai) ((keep 27 (by decide)).trans left)
    ((keep 28 (by decide)).trans right)
  have opened := prep.enlarge (low_sub p n i (by decide))
  have de := data.keep lay ((fd.trans opened.frame).mono full)
  have sp := lay.rowSpace i t.2.1 t.2.2
  obtain ⟨v, scan, rowDone, _⟩ := row_exact sp (fit.edge t) wx
    ⟨args, de.table _, de.table _⟩ dim
  have routeDone : v (p.outR+i.val) = (route R D t : ℤ) :=
    (scan.frame _ (lay.route_free i)).trans
      ((prep.frame _ (by rw [mem_rg]; omega)).trans word)
  have cnt : v 23 = (k.val : ℤ) :=
    (scan.frame _ (by rw [rowWrites, Finset.mem_union, mem_inner, mem_rg]; omega)).trans
      ((prep.frame 23 (by decide)).trans ((keep 23 (by decide)).trans
        ((get.frame 23 (by decide)).trans next)))
  exact ⟨v, start.seq (read.seq (posted.seq (opened.seq (scan.enlarge (row_sub p n i))))),
    cnt, rowDone, routeDone⟩

#print axioms body_exact

end CVPRelease.EmitPairs
