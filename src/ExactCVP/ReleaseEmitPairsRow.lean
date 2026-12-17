import ExactCVP.ReleaseEmitPairsColumn

/-!
# A forward row loop with a completed prefix

The row proof uses only the two named rows, the destination and the live
registers. Neither the input rows nor their addresses have to be distinct.
-/

namespace CVPRelease.EmitPairs

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open CVP.IntegerAveraging Chronology
open Edge (Log Observed ExactRun loopLog)
open Chunks (Access blockLog indirect)

variable {W : Window} {m v : Mem} {a b c n w j : ℕ} {x y : Vec n}

structure Resident (a b c : ℕ) (x y : Vec n) (m : Mem) : Prop where
  args : RowArgs a b c n m
  left : Edge.RowAt m a x
  right : Edge.RowAt m b y

theorem Resident.keep (s : Resident a b c x y m) (sp : RowSpace W a b c n)
    (fr : SameOutside (rowWrites c n) m v) : Resident a b c x y v := by
  have hc := sp.outHigh
  have reg (i : ℕ) (hi : i < 30 ∨ i = 211) : v i = m i :=
    fr _ (by rw [rowWrites, Finset.mem_union, mem_inner, mem_rg]; omega)
  have src {p : ℕ} (high : 256 < p) (sep : Disjoint (rg p n) (rg c n)) (i : Fin n) :
      v (p+i.val) = m (p+i.val) := by
    have mem : p+i.val ∈ rg p n := mem_rg.mpr ⟨Nat.le_add_right .., Nat.add_lt_add_left i.isLt _⟩
    exact fr _ (by rw [rowWrites, Finset.mem_union, mem_inner]
                   exact not_or.mpr ⟨by omega, Finset.disjoint_left.mp sep mem⟩)
  exact ⟨⟨(reg 20 (by decide)).trans s.args.one, (reg 21 (by decide)).trans s.args.two,
    (reg 211 (by decide)).trans s.args.dim, (reg 27 (by decide)).trans s.args.left,
    (reg 28 (by decide)).trans s.args.right, (reg 29 (by decide)).trans s.args.out⟩,
    fun i => (src sp.leftHigh sp.leftFree i).trans (s.left i),
    fun i => (src sp.rightHigh sp.rightFree i).trans (s.right i)⟩

/-- Exactly n-j consecutive output coordinates are already correct. -/
structure Scanning (a b c : ℕ) (x y : Vec n) (j : ℕ) (m : Mem) : Prop where
  data : Resident a b c x y m
  count : m 30 = (j : ℤ)
  done : ∀ i : Fin n, i.val < n-j → m (c+i.val) = midpoint x y i

theorem Scanning.control (s : Scanning a b c x y j m) (sp : RowSpace W a b c n) :
    Scanning a b c x y j (m.update ctl 1) := by
  have ctrl : ctl ∈ rowWrites c n := Finset.mem_union_left _ (by decide)
  refine ⟨s.data.keep sp ((SameOutside.refl _ m).update ctrl 1),
    by simp [Finsupp.update_apply, show ctl = 256 from rfl, s.count], ?_⟩
  intro i hi
  have high := sp.outHigh
  have ne : c+i.val ≠ ctl := by change c+i.val ≠ 256; omega
  simp [Finsupp.update_apply, ne, s.done i hi]

theorem Scanning.step (k : Fin n) (s : Scanning a b c x y (k.val+1) m)
    (sp : RowSpace W a b c n) (fit : ForestBound.PairFits w x y)
    (wide : w+1 ≤ (W.env 0).width) :
    ∃ v, Trace W column m v (5+5) (rowWrites c n) (columnLog a b c x y k) ∧
      Scanning a b c x y k.val v := by
  let i := forward k
  obtain ⟨t, first, count, pa, pb, pc⟩ := column_exact sp s.data.args k s.count
  have same := s.data.keep sp (first.frame.mono Finset.subset_union_left)
  have al := sp.leftHigh
  have ah := sp.leftEnd
  have bl := sp.rightHigh
  have bh := sp.rightEnd
  have cl := sp.outHigh
  have ch := sp.outEnd
  have ha : 256 < a+i.val := by omega
  have hb : 256 < b+i.val := by omega
  obtain ⟨v, last, value⟩ := average_exact ha (by omega : a+i.val < W.hi)
    hb (by omega : b+i.val < W.hi) (by omega : c+i.val < W.hi) same.args.two
    pa pb pc (same.left i) (same.right i) (fit.left.size i) (fit.right.size i)
    (fit.sum_size i) (fit.average.size i) wide
  have insertSub : insert (c+i.val) innerRegs ⊆ rowWrites c n :=
    Finset.insert_subset (Finset.mem_union_right _
      (mem_rg.mpr ⟨Nat.le_add_right .., Nat.add_lt_add_left i.isLt _⟩)) Finset.subset_union_left
  have path := (first.enlarge (Finset.subset_insert (c+i.val) innerRegs)).seq (last.enlarge (Finset.insert_subset (Finset.mem_insert_self ..)
    ((by decide : rg 32 2 ⊆ innerRegs).trans (Finset.subset_insert _ _))))
  have all := path.enlarge insertSub
  refine ⟨v, all, s.data.keep sp all.frame,
    (last.frame 30 (by rw [Finset.mem_insert, mem_rg]; omega)).trans count, ?_⟩
  intro r hr
  have idx : i.val = n-(k.val+1) := rfl
  by_cases eq : r.val = i.val
  · rw [show r = i from Fin.ext eq]
    exact value
  · exact (path.frame _ (by rw [Finset.mem_insert, mem_inner]; omega)).trans (s.done r (by omega))

/-- The control transfer of the final failed test is included even for n=0. -/
theorem row_exact (sp : RowSpace W a b c n) (fit : ForestBound.PairFits w x y)
    (wide : w+1 ≤ (W.env 0).width) (data : Resident a b c x y m)
    (count : m 30 = (n : ℤ)) :
    ∃ v, Trace W row m v (rowTicks n) (rowWrites c n) (rowLog a b c x y) ∧
      Edge.RowAt v c (midpoint x y) ∧ v 30 = 0 := by
  have start : Scanning a b c x y n m := ⟨data, count, fun i hi => by omega⟩
  have hi := sp.outEnd
  have lo := sp.outHigh
  have ctrl : ctl ∈ rowWrites c n := Finset.mem_union_left _ (by decide)
  obtain ⟨v, path, done, _⟩ := Trace.countdown (reg := 30) (I := Scanning a b c x y)
    (b := column) (by change 256 < W.hi; omega) ctrl (by omega : n ≤ W.hi)
    (columnLog_length a b c x y) (fun _ _ inv => inv.count)
    (fun _ _ inv => inv.control sp) (fun k _ inv => inv.step k sp fit wide) start
  exact ⟨v, path, fun i => done.done i (by omega), by simpa using done.count⟩

#print axioms row_exact

end CVPRelease.EmitPairs
