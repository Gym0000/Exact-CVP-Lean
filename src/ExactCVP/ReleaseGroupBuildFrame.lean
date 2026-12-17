import ExactCVP.ReleaseGroupBuildAdapters

/-! # Prefix protection, including the original scalar arguments -/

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

variable {x : Sources} {u r v m n w : ℕ} {s z : Memory}
  {C : Twice.Cleared m n} {A : IntTable u n} {Y : IntTable v n}
  {h : Fin n → ℤ} {p : Pairs r u}

variable {W : Window} {g : ℕ} {F : Finset ℕ}

/-- Low words reserved by the setup. Control 256 belongs to the structured
compiler. The future slice index at 209 is outside this set. -/
def Low (i : ℕ) : Prop :=
  (20 ≤ i ∧ i < 30) ∨ (200 ≤ i ∧ i ≤ 208) ∨ (213 ≤ i ∧ i ≤ 216) ∨
  i = 219 ∨ (225 ≤ i ∧ i ≤ 227) ∨ (229 ≤ i ∧ i ≤ 246) ∨ i = 249 ∨ i = 256

theorem row_low {i : ℕ} (hi : i ∈ rowRegs) : Low i := by
  simp only [rowRegs, Finset.mem_insert, Finset.mem_singleton] at hi
  unfold Low
  omega

theorem order_low {i : ℕ} (hi : i ∈ orderRegs) : Low i := by
  rw [orderRegs, Finset.mem_union, mem_rg, Finset.mem_singleton] at hi
  unfold Low
  omega

theorem pipeline_location {i : ℕ}
    (hi : i ∈ OtherRows.pipelineWrites (plan x r v m n).left (plan x r v m n).right r v m n) :
    Low i ∨ x.d ≤ i ∧ i < (plan x r v m n).sorted := by
  rcases Finset.mem_union.mp hi with left | right
  · rw [LabelMaterial.writes_eq] at left
    rcases Finset.mem_union.mp left with reg | data
    · left
      rw [LabelMaterial.scratch_cells] at reg
      unfold Low
      omega
    · right
      have h := prior_range i data
      simp only [plan] at h ⊢
      omega
  · rcases Finset.mem_union.mp right with reg | data
    · left
      rw [OtherRows.mem_scratch] at reg
      unfold Low
      omega
    · exact Or.inr ⟨payload_start i data, (payload_range i data).2⟩

theorem sort_location {i : ℕ} (hi : i ∈ (plan x r v m n).orderWrites r g) :
    ((20 ≤ i ∧ i < 30) ∨ i = 203 ∨ i = 205 ∨ i = 206 ∨ i = 256) ∨
      (plan x r v m n).sorted ≤ i ∧ i < (plan x r v m n).desc + 2*g := by
  rw [Plan.orderWrites, GroupOrder.mem_writes] at hi
  simp only [plan] at hi ⊢
  omega

/-- The pair buffer has capacity r. Even the unused suffix of that buffer
is protected at every prefix when g groups are returned. -/
theorem write_location {i : ℕ} (hi : i ∈ writes x r v m n g) :
    Low i ∨ x.d ≤ i ∧ i < (plan x r v m n).desc + 2*g := by
  rcases Finset.mem_union.mp hi with a | a
  · exact Or.inl (row_low a)
  rcases Finset.mem_union.mp a with a | a
  · rcases pipeline_location a with reg | data
    · exact Or.inl reg
    · right
      simp only [plan] at data ⊢
      omega
  rcases Finset.mem_union.mp a with a | a
  · exact Or.inl (order_low a)
  rcases sort_location a with reg | data
  · left
    unfold Low
    omega
  · right
    simp only [plan] at data ⊢
    omega

/-- The protected low ports and all resident high words below d. -/
structure Protect (x : Sources) (F : Finset ℕ) : Prop where
  low : ∀ i, i ≤ 256 → ¬ Low i → i ∉ F
  high : ∀ i, 256 < i → i < x.d → i ∉ F

theorem protect (b : Space x u r v m n) (g : ℕ) : Protect x (writes x r v m n g) := by
  have := b.start
  constructor
  · intro i hi hl hit
    rcases write_location hit with h | h
    · exact hl h
    · omega
  · intro i hi hl hit
    rcases write_location hit with h | h
    · unfold Low at h
      omega
    · omega

theorem protect_row (x : Sources) : Protect x rowRegs := by
  refine ⟨fun _ _ h e => h (row_low e), ?_⟩
  intro i hi _ e
  have h := row_low e
  unfold Low at h
  omega

theorem Protect.free (f : Protect x F) {a k : ℕ} (b : Below x.d a k) : Disjoint (rg a k) F := by
  refine Finset.disjoint_left.mpr fun i hi => f.high i (b.high.trans_le (mem_rg.mp hi).1)
    ((mem_rg.mp hi).2.trans_le b.bound)

theorem Ports.keep (d : Ports x u r v m n s) (f : Protect x F) (fr : SameOutside F s z) :
    Ports x u r v m n z := by
  constructor <;> refine (fr _ (f.low _ (by decide) (by unfold Low; decide))).trans ?_
  · exact d.num
  · exact d.cols
  · exact d.matrix
  · exact d.other
  · exact d.second
  · exact d.countY
  · exact d.count
  · exact d.rows
  · exact d.shift
  · exact d.ids
  · exact d.first
  · exact d.countA
  · exact d.free

theorem Entry.keep (e : Entry x C A Y h p s) (b : Space x u r v m n) (f : Protect x F)
    (fr : SameOutside F s z) : Entry x C A Y h p z :=
  ⟨e.ports.keep f fr, LabelMaterial.keepTable e.matrix (f.free b.matrix) fr,
    LabelMaterial.keepRow e.first (f.free b.first) fr,
    LabelMaterial.keepRow e.second (f.free b.second) fr,
    LabelMaterial.keepTable e.rows (f.free b.rows) fr,
    LabelMaterial.keepTable e.other (f.free b.other) fr,
    LabelMaterial.keepRow e.shift (f.free b.shift) fr, e.ids.keep (f.free b.ids) fr⟩

/-- Physical value equations relative to the initial memory. -/
structure Preserved (x : Sources) (r v m n g : ℕ) (s z : Memory) : Prop where
  outside : SameOutside (writes x r v m n g) s z
  parked : ∀ i, 256 < i → i < x.d → z i = s i
  suffix : ∀ i, (plan x r v m n).desc + 2*g ≤ i → z i = s i
  index : z 209 = s 209

theorem preserved (b : Space x u r v m n) (fr : SameOutside (writes x r v m n g) s z) :
    Preserved x r v m n g s z := by
  have f := protect b g
  refine ⟨fr, fun i hi lt => fr i (f.high i hi lt), ?_,
    fr _ (f.low _ (by decide) (by unfold Low; decide))⟩
  intro i hi
  apply fr
  intro hit
  rcases write_location hit with reg | data
  · have := b.start
    simp only [plan] at hi
    unfold Low at reg
    omega
  · exact hi.not_gt data.2

theorem Preserved.above (d : Preserved x r v m n g s z) (small : g ≤ r) :
    ∀ i, (plan x r v m n).next ≤ i → z i = s i := by
  intro i hi
  apply d.suffix
  simp only [plan] at hi ⊢
  omega

#print axioms write_location
#print axioms Entry.keep
#print axioms preserved
#print axioms Preserved.above

end CVPRelease.GroupBuild
