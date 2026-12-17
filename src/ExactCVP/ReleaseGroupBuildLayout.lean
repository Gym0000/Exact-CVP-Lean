import ExactCVP.ReleaseGroupBuildPlan

/-! # Spatial obligations of all three components -/

namespace CVPRelease.GroupBuild

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (TableAt RowAt Fits FitsTable ExactRun)
open Split (IntTable)
open LabelMaterial (Pairs)
open GroupSlice (packed records)
open TileRows (chosen)

open LabelMaterial (Buffer gathered vectors products both)
open OtherRows (payload priorOutputs)

variable {x : Sources} {u r v m n w : ℕ} {s z : Memory}
  {C : Twice.Cleared m n} {A : IntTable u n} {Y : IntTable v n}
  {h : Fin n → ℤ} {p : Pairs r u}

variable {W : Window} {d a k : ℕ} {F : Finset ℕ}

theorem Below.buffer (b : Below d a k) (fit : d ≤ W.hi) : Buffer W a k :=
  ⟨b.high, b.bound.trans fit⟩

theorem Below.free (b : Below d a k) (after : ∀ i ∈ F, d ≤ i) : Disjoint (rg a k) F := by
  refine Finset.disjoint_left.mpr fun i hi hi' => ?_
  exact (mem_rg.mp hi).2.not_ge (b.bound.trans (after i hi'))

theorem Room.start (q : Room W x u r v m n w) : x.d ≤ W.hi := by
  have e := q.endpt
  rw [plan_end] at e
  exact (Nat.le_add_right ..).trans e

theorem gather_range (i : ℕ) (hi : i ∈ gathered (plan x r v m n).left r n) :
    x.d ≤ i ∧ i < (plan x r v m n).left.mid := by
  simp only [gathered, vectors, both, Finset.mem_union, mem_rg, plan] at hi
  simp only [plan]
  omega

theorem product_range (i : ℕ) (hi : i ∈ products (plan x r v m n).left r m) :
    (plan x r v m n).left.mid ≤ i ∧ i < (plan x r v m n).right.work := by
  simp only [products, both, Finset.mem_union, mem_rg, plan] at hi
  simp only [plan]
  omega

theorem prior_range (i : ℕ) (hi : i ∈ priorOutputs (plan x r v m n).left r m n) :
    x.d ≤ i ∧ i < (plan x r v m n).right.work := by
  rcases Finset.mem_union.mp hi with e | e
  · have h := gather_range _ e
    simp only [plan] at h ⊢
    omega
  · have h := product_range _ e
    simp only [plan] at h ⊢
    omega

theorem payload_range (i : ℕ) (hi : i ∈ payload (plan x r v m n).right v m n) :
    (plan x r v m n).right.work ≤ i ∧ i < (plan x r v m n).sorted := by
  simp only [payload, plan, Finset.mem_union, mem_rg] at hi
  simp only [plan]
  omega

theorem payload_start (i : ℕ) (hi : i ∈ payload (plan x r v m n).right v m n) :
    x.d ≤ i := by
  have h := payload_range _ hi
  simp only [plan] at h
  omega

theorem material_layout (b : Space x u r v m n) (q : Room W x u r v m n w) :
    LabelMaterial.Layout W (plan x r v m n).left u r m n := by
  have g : ∀ i ∈ gathered (plan x r v m n).left r n, x.d ≤ i :=
    fun i hi => (gather_range i hi).1
  have f : ∀ i ∈ products (plan x r v m n).left r m, x.d ≤ i :=
    fun i hi => (prior_range (x := x) (v := v) (m := m) (n := n) (r := r) i
      (Finset.mem_union_right _ hi)).1
  have e := q.endpt
  have := b.start
  simp only [plan] at e
  refine ⟨⟨b.rows.buffer q.start, b.shift.buffer q.start, b.ids.buffer q.start,
    ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩, ⟨?_,?_⟩, ?_, b.rows.free g, b.shift.free g, b.ids.free g⟩,
    b.matrix.buffer q.start, b.first.buffer q.start, ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩,
    b.matrix.free g, b.first.free g, b.matrix.free f, b.first.free f, b.rows.free f,
    b.shift.free f, b.ids.free f, ?_⟩
  all_goals
    first
    | apply Finset.disjoint_left.mpr
      intro i hi hj
      simp only [gathered, vectors, products, both, plan, Finset.mem_union, mem_rg] at hi hj
      omega
    | simp only [plan]
      omega

theorem rows_layout (b : Space x u r v m n) (q : Room W x u r v m n w) :
    OtherRows.Layout W (plan x r v m n).right v m n := by
  have f : ∀ i ∈ payload (plan x r v m n).right v m n, x.d ≤ i := payload_start
  have e := q.endpt
  have := b.start
  simp only [plan] at e
  refine ⟨(le_max_right ..).trans q.high, b.matrix.buffer q.start, b.shift.buffer q.start,
    b.other.buffer q.start, b.second.buffer q.start, ⟨?_,?_⟩, ⟨?_,?_⟩, ?_,
    b.matrix.free f, b.shift.free f, b.other.free f, b.second.free f⟩
  all_goals
    first
    | apply Finset.disjoint_left.mpr
      intro i hi hj
      simp only [plan, mem_rg] at hi hj
      omega
    | simp only [plan]
      omega

/-- Both calls use the same matrix and shift, and neither destroys
any input of the other call. The work vector is allocated just once. -/
theorem joint_layout (b : Space x u r v m n) (q : Room W x u r v m n w) :
    OtherRows.JointLayout W (plan x r v m n).left (plan x r v m n).right u r v m n := by
  have f : ∀ i ∈ payload (plan x r v m n).right v m n, x.d ≤ i := payload_start
  have g : ∀ i ∈ priorOutputs (plan x r v m n).left r m n, x.d ≤ i :=
    fun i hi => (prior_range i hi).1
  refine ⟨material_layout b q, rows_layout b q,
    ⟨b.rows.free f, b.ids.free f, b.first.free f, ?_⟩, b.other.free g, b.second.free g⟩
  exact Finset.disjoint_left.mpr fun i hi hj => (prior_range i hi).2.not_ge (payload_range i hj).1

def Plan.OrderLayout (l : Plan) (W : Window) (r n : ℕ) :=
  GroupOrder.Layout W l.left.label l.sorted l.tab l.stop l.desc r n

theorem order_layout (b : Space x u r v m n) (q : Room W x u r v m n w) :
    (plan x r v m n).OrderLayout W r n := by
  have e := q.endpt
  have := b.start
  simp only [plan] at e
  refine ⟨⟨⟨?_,?_⟩, ⟨⟨?_,?_⟩,⟨?_,?_⟩,Or.inl ?_⟩, Or.inl ?_, Or.inl ?_, q.sort⟩,
    ⟨?_,?_⟩, ⟨?_,?_⟩, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_,
    Or.inl ?_, Or.inl ?_⟩ <;> simp only [plan] <;> omega

#print axioms material_layout
#print axioms joint_layout
#print axioms order_layout

end CVPRelease.GroupBuild
