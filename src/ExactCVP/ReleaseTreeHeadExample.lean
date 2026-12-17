import ExactCVP.ReleaseTreeHeadFamily
import ExactCVP.ReleaseTreeHeadMixed

/-! # A compatible family with a genuine binary rectangle and a positive cut

This test varies the logical basis along with the key so that the level
basis is the identity. It exhibits the generality of the direct interface.
For a fixed basis use the integer chart implementation in the mixed case.
-/

namespace CVPRelease.TreeHead

open LinftySVP.Algorithm (Memory State Program bits run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber
open EndLeaf (Request)

namespace Family.Example
open RationalChart
open scoped Matrix

variable {d r c : ℕ} (hc : c ≤ 15*d+r) (M N : Maps (15*d) r)

noncomputable def transform (M : Maps (15*d) r) := (Int.castRingHom ℚ).mapMatrix (Shear.T M 1)

theorem unit_det : IsUnit (transform M).det := by
  rw [transform,← RingHom.map_det,Shear.det_T,map_pow,map_ofNat,isUnit_iff_ne_zero]
  positivity

/-- Logical label only. No inverse, basis, or binary matrix is
presupposed in the entry memory. -/
noncomputable def request (hc : c ≤ 15*d+r) (M : Maps (15*d) r) :
    Request d r (15*d+r) c :=
  ⟨(transform M)⁻¹,hc,fun _ => 0,1,1,0,1,[fun _ => 0],by simp,M⟩

theorem full : LinearIndependent ℚ (request hc M).A.col := by
  apply Matrix.linearIndependent_cols_of_det_ne_zero
  change (transform M)⁻¹.det ≠ 0
  rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
  exact inv_ne_zero (unit_det M).ne_zero

theorem level : levelMatrix (request hc M).A M 1 = 1 := by
  rw [levelMatrix_eq]
  exact Matrix.nonsing_inv_mul _ (unit_det M)

theorem same_width (V : ℚ) :
    levelWidthSq (request hc M).A M 1 hc V = levelWidthSq (request hc N).A N 1 hc V := by
  rw [levelWidthSq,levelWidthSq,level,level]

theorem blank_width (V : ℚ) :
    levelWidthSq (request hc M).A (RationalReader.blanks d r) 1 hc V =
    levelWidthSq (request hc M).A M 1 hc V := by
  funext i
  rw [levelWidthSq_eq,levelWidthSq_eq,Shear.T_diag,Shear.T_diag]

private theorem stride_eq {D : ℕ} (q : Request d r D c) :
    LeafPorts.stride q = ScalarBounds.tapeBound
      (RationalReader.width q.A q.hk q.J (Pick.qSq q.Q q.nOrig q.i)) (q.nOrig^3) := rfl

theorem same_bound (V : ℚ) : RationalReader.width (request hc M).A hc 1 V =
      RationalReader.width (request hc N).A hc 1 V := by
  unfold RationalReader.width
  rw [blank_width,blank_width,same_width hc M N]

theorem same_stride : LeafPorts.stride (request hc M) = LeafPorts.stride (request hc N) := by
  simp only [stride_eq,request]
  rw [show RationalReader.width (transform M)⁻¹ hc 1 (Pick.qSq 1 1 0) =
    RationalReader.width (transform N)⁻¹ hc 1 (Pick.qSq 1 1 0) from same_bound hc M N _]

theorem same_pairs :
    (request hc M).base.leaf.problem.widths = (request hc N).base.leaf.problem.widths := by
  have h : (request hc M).base.leaf.problem.q = (request hc N).base.leaf.problem.q :=
    same_width hc M N (Pick.qSq 1 1 0)
  rw [ReverseRAM.Problem.widths,ReverseRAM.Problem.widths,h]

private theorem rows_eq {D w p v u : ℕ} (x : ReverseRAM.Problem d r D c w p)
    (y : ReverseRAM.Problem d r D c v u) (eq : x.matrix = y.matrix) (t : x.t = y.t) :
    x.rows = y.rows := by
  have row (i : Fin c) : x.rowWords i = y.rowWords i := by
    rw [x.row_eq,y.row_eq,eq,t]
  simp only [ReverseRAM.Problem.rows,row]

private theorem equal_data {D : ℕ} (q u : Request d r D c)
    (A : levelMatrix q.A q.M q.J = levelMatrix u.A u.M u.J) (t : q.t = u.t) :
    q.base.leaf.problem.rows = u.base.leaf.problem.rows :=
  rows_eq q.base.leaf.problem u.base.leaf.problem A t

theorem same_rows :
    (keyed (request hc M) M).base.leaf.problem.rows = (request hc N).base.leaf.problem.rows :=
  equal_data (keyed (request hc M) M) (request hc N) ((level hc M).trans (level hc N).symm) rfl

theorem mass : LeafPorts.mass (request hc M) = 32 := by
  let x := request hc M
  have bound := IntegerTable.total_bounds (RationalReader.score x.A x.t x.xs.get)
    x.pos x.base.variance 5 (x.base.variance_pos (show (0:ℚ) < 1 from zero_lt_one))
  exact Nat.le_antisymm bound.2 bound.1

theorem same_sums {a : Args} {m : Memory} (h : Entry a (request hc N) m) :
    WordsAt m a.sums (LeafPorts.cumulative (request hc M)) := by
  have total := h.total
  rw [mass] at total
  apply CenterRAM.coord_fields.mpr
  intro i
  have atZero : i.val = 0 := by have : i.val < 1 := i.isLt; omega
  rw [atZero]
  refine total.trans ?_
  rw [← mass hc M]
  change (Weights.Pure.total (Suffix.lookup (request hc M).base.leaf.tab) : ℤ) = _
  rw [Weights.Pure.total_eq,← Lookup.total_eq (Suffix.lookup (request hc M).base.leaf.tab)
    (request hc M).pos]
  exact congrArg (fun j => (Weights.cumulative (Suffix.lookup (request hc M).base.leaf.tab)
    j : ℤ)) (Fin.ext atZero.symm)

theorem change_basis {a : Args} {m : Memory} (h : Entry a (request hc N) m) :
    Entry a (request hc M) m := by
  have v := h.regs
  have b := h.fit
  refine ⟨h.header,⟨v.children,v.sums,v.table,v.rank,v.orig,v.rows,v.cut,v.pairs,?_⟩,
    ⟨b.high,b.sumsHigh,b.tableHigh,b.rowsHigh,b.qsHigh,b.sums,b.records,b.rows,b.pairs⟩,
    ⟨h.valid.level,full hc M,h.valid.positive,h.valid.original⟩,same_sums hc M N h,h.records,?_⟩
  · rw [same_stride hc M N]
    exact v.stride
  · rw [same_pairs hc M N]
    exact h.pairs

theorem realizable (old : Memory) :
    let x := packed (Boundary.counters 2) (request hc (zeroMap d r)) 258 (c*(2+2*(15*d+r)))
    ∃ m, Compatible x (request hc) m ∧ Dirty x old m := by
  let q := request hc (zeroMap d r)
  have v : Valid (Boundary.counters 2) q :=
    ⟨rfl,full hc _,show (0:ℚ) < 1 from zero_lt_one,Nat.zero_lt_one⟩
  have p := pack _ q old (b := 258) (by decide) v q.base.leaf.problem.rows
  rw [q.base.leaf.problem.rows_length] at p
  obtain ⟨m,h,words,dirty⟩ := p
  refine ⟨m,⟨fun M => change_basis hc M _ h,by simp only [packed]; omega,?_⟩,dirty⟩
  intro M
  rw [same_rows hc M (zeroMap d r)]
  exact words

/-- The original image can handle a nonempty cut and 15 random bits
when the family, including its varying basis, fits one old chart. -/
theorem positive (old : Memory) (pc clock peak : ℕ) (tail : Program) :
    let F := request (d := 1) (r := 1) (c := 1) (by decide)
    let a := packed (Boundary.counters 2) (ref F) 258 34
    let P := EndLeaf.Boundary.host pc text tail
    ∃ m, Compatible a F m ∧ Dirty a old m ∧
      let s := Boundary.initial m pc clock peak
      ∃ ret, run P (ticks a (ref F)) s = (MatrixDraw.law 1 1).map ret ∧
        ∀ M, (ret M).pc = pc+165 ∧ (batch a (F M) M pc).Valid ∧
          (batch a (F M) M pc).Input (ret M).mem ∧ read 1 1 (ret M) = M := by
  intro F a P
  obtain ⟨m,h,dirty⟩ := realizable (d := 1) (r := 1) (c := 1) (by decide) old
  refine ⟨m,h,dirty,?_⟩
  intro s
  obtain ⟨_,_,_,ret,e⟩ := execute (P := P) (s := s) (a := a) (F := F) h rfl
    (EndLeaf.Boundary.host_at pc text tail)
  exact ⟨ret,e.physical,fun M =>
    ⟨(e.delivery M).pc,(e.delivery M).valid,(e.delivery M).input,(e.delivery M).readback⟩⟩

#print axioms realizable
#print axioms positive

end Family.Example
end CVPRelease.TreeHead

