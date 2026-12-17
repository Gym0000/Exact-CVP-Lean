import ExactCVP.ReleaseOrigMeterFixture
import ExactCVP.ReleaseOrigMeterGrid

/-! # Supported boundary cases and signed row transport -/

namespace CVPRelease.OrigMeter.Boundary

open LinftySVP.Algorithm (Memory Program State)
open RootReturn (Data)
open ListSpine (children law pick variance arguments ceiling)
open OriginalCast (widen child perTree slots extra)
open OriginalCast.Boundary (sample full selected small_cut)
open ForestLoop (Batch)
open SpineBudget (listVolume rowLimit)

variable {m n : ℕ} {D : Data m n}

theorem vacant_eq (hd : 15*D.d ≤ n) :
    perTree hd D.A D.t (variance D) D.a [] =
      VacantForest.reserve (Batch.fromArgs (arguments D 0)) := by
  unfold perTree ForestSwitch.step
  dsimp only
  split
  · rename_i pos
    exact False.elim (Nat.lt_irrefl 0 pos)
  · rfl

theorem fresh_eq (hd : 15*D.d ≤ n) (C : children D) (ne) :
    perTree hd D.A D.t (variance D) D.a C =
      FreshForest.reserve (Batch.fromArgs (arguments D 0)) (reader hd C ne) := by
  unfold perTree ForestSwitch.step
  dsimp only
  split
  · rfl
  · contradiction

/-- The all-false recursive draw gives a genuine empty child at cut zero.
The shared arrays occupy zero cells. The tree reservation is still positive. -/
theorem vacant :
    let D := instanceData sample 0 0 0 2 33554432
    let hd : 15*D.d ≤ 1 := Nat.zero_le _
    Allowed D ∧ [] ∈ (law D).support ∧ (pick D).cut.val = 0 ∧
      slots 1 D.d D.a = 3584 ∧ listVolume 1 D.d D.a = 10976 ∧
      perTree hd D.A D.t (variance D) D.a [] = 38538 ∧
      extra hd D.A D.t (variance D) D.a [] = 8636096 ∧
      extra hd D.A D.t (variance D) D.a [] ≤ reserve 1 D.d D.a 24 := by
  intro D hd
  have q : variance D = 1/16777216 := by
    change ((2:ℤ):ℚ) / ((33554432:ℤ):ℚ) = _
    norm_num
  have cut : (pick D).cut.val = 0 := by rw [pick,q]; exact small_cut.1
  have ok : Allowed D := decide_eq_true (Nat.zero_le _)
  have mem : [] ∈ (law D).support :=
    RecursiveWidth.empty_mem_support_iff.mpr (cut.trans_lt (by decide : 0 < 1))
  have idx : (pick D).index = 1 := by
    have h := Pick.choose_min (Projector.squares D.A) (variance D) (by decide : 0 < 1)
    exact Nat.le_antisymm (h.2.1.trans (by decide)) h.1
  have step : perTree hd D.A D.t (variance D) D.a [] = 38538 := by
    rw [vacant_eq hd,arguments,idx]
    change VacantForest.reserve (Batch.fromArgs (ForestArgs.listArgs 1 0 0 1 0)) = 38538
    decide
  have depth : SpineLaw.depth 1 (pick D).index ≤ 24 := by rw [idx]; decide
  refine ⟨ok,mem,cut,show slots 1 0 0 = _ by decide,show listVolume 1 0 0 = _ by decide,
    step,?_,extra_le hd ok mem (by decide) (by decide) depth ?_⟩
  · rw [extra,step]
    change OriginalCast.shared 2 1 (pick D).cut.val 0 + slots 1 0 0*1 +
      ForestInput.count 1 4*38538 = _
    rw [cut]
    decide
  · intro pos
    exact False.elim (Nat.lt_irrefl 0 pos)

/-- A full cut has one row with zero payload. The count selects the fresh
arm and all four table addresses agree with the explicit layout. -/
theorem terminal (f : ℕ) :
    let D := instanceData sample 0 0 0 6 6
    let C : children D := [fun _ => 0]
    let hd : 15*D.d ≤ 1 := Nat.zero_le _
    let p := outputs D C f
    C ∈ (law D).support ∧ ForestArgs.rowWords C = [] ∧
      p.table = f+6 ∧ p.sums = f+10 ∧ p.rows = f+11 ∧ p.qs = f+14 ∧
      (forestArgs D C f).f = f+16 ∧
      ∃ ne, perTree hd D.A D.t (variance D) D.a C =
        FreshForest.reserve (Batch.fromArgs (arguments D 0)) (reader hd C ne) := by
  intro D C hd p
  have q : variance D = 1 := by change ((6:ℤ):ℚ) / ((6:ℤ):ℚ) = 1; norm_num
  have cut : (pick D).cut.val = 1 := by rw [pick,q]; exact selected.2.1
  have mem : C ∈ (law D).support := by
    rw [law,RecursiveWidth.full_cut (A := D.A) (v := variance D) cut]
    exact (PMF.mem_support_pure_iff ..).mpr rfl
  have payload : ForestArgs.rowWords C = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [ForestArgs.rowWords_length]
    change 1 * (1 - (pick D).cut.val) = 0
    rw [cut]
  have row : p.rows = f+11 := by
    change WeightFrame.frontier f 2 1 (pick D).cut.val 1 = _
    rw [cut]
    rfl
  have lay := output_layout D C f
  change f ≤ p.table ∧ p.table + 1*(1-(pick D).cut.val) + 4*1 = p.sums ∧
    p.sums + 1 = p.rows ∧ p.rows + (pick D).cut.val*1 + (pick D).cut.val + (pick D).cut.val =
      p.qs ∧ p.qs + 2*(pick D).cut.val = (forestArgs D C f).f at lay
  rw [cut] at lay
  refine ⟨mem,payload,by omega,by omega,row,by omega,by omega,?_,?_⟩
  · exact Nat.succ_pos 0
  · exact fresh_eq hd C _

/-- Nonzero split at the equality case of the filter, with a provably
unreduced basis. Both the surviving rank and the transported rank are one. -/
theorem threshold (t : Fin 17 → ℚ) :
    ∃ A : Spec.Basis 17 17, ¬ Projector.Reduced A ∧
      let D := instanceData A t 1 0 3 3
      let hd : 15*D.d ≤ 17 := (by decide : 15*1 ≤ 17)
      Allowed D ∧ SpineLaw.rank D.A (variance D) = 1 ∧ [] ∈ (law D).support ∧
      ∀ C ∈ (law D).support, C.length ≤ rowLimit 17 1 ∧
        extra hd D.A D.t (variance D) D.a C ≤
          reserve 17 1 0 (spaceWidth 17 ((Spec.cvpBits A t).length + 2)) := by
  obtain ⟨A,ind,bad,yes,_,rank,_⟩ := SpineBudget.Boundary.positive_split t
  refine ⟨A,bad,?_⟩
  intro D hd
  have q : variance D = 1 := by change ((3:ℤ):ℚ) / ((3:ℤ):ℚ) = 1; norm_num
  have ok : Allowed D := by rw [Allowed,q]; exact yes
  have dim : SpineLaw.rank D.A (variance D) = 1 := by rw [q]; exact rank
  have mem : [] ∈ (law D).support := by
    apply RecursiveWidth.empty_mem_support_iff.mpr
    unfold SpineLaw.rank at dim
    omega
  have seed : (3:ℕ).size ≤ (Spec.cvpBits A t).length + 2 :=
    (by decide : (3:ℕ).size ≤ 2).trans (Nat.le_add_left ..)
  have data : Fields D ((Spec.cvpBits A t).length + 2) :=
    Fields.of_wire ind (Nat.le_add_right ..) seed seed
  exact ⟨ok,dim,mem,fun _ hm => ⟨supported_length ok hm,extra_of_fields data
    (by decide : 0 < 3) ind (q.symm ▸ one_pos) hd ok hm⟩⟩

/-- The live context exists at both ends of the interval even when an
auxiliary advance has arbitrarily many bits. With the full cut, the
actual singleton's payload is empty, so its base may equal f. -/
theorem endpoints (old : Memory) (P : Program) (r : ℕ) :
    let D := instanceData sample 0 0 0 6 6
    let g := D.moves
    let G := g + (1+1)*2
    let H := G + CacheRAM.cells 1
    let C : children D := [fun _ => 0]
    let w := (Spec.cvpBits sample 0).length + 3
    let v := siteWidth H (2^r) 37 P.length
    ∃ s : State, ∃ h : ListSpine.Entry D H g G s,
      s.pc = 37 ∧ s.mem 171 = 6 ∧ s.mem 172 = 6 ∧ s.mem 257 = old 257 ∧
      ∀ f, f = H+14 ∨ f = ceiling D H g G (2^r) →
        ∃ ctx : Context h.split f G C,
          OriginalCast.prefixPrice ctx D.t g f (37+5459) ≤ 2*prefixUnit 1 D.a w v ∧
          SwitchInputs h.split C f P.length 37 (switchWidth 1 D.a w v) ∧
          f + extra h.split D.A D.t (variance D) D.a C ≤ H + allowance 1 D.d D.a w (2^r) := by
  intro D g G H C w v
  obtain ⟨s,h,pc,_,_,num,den,gap⟩ := entry (d := 0) (by decide) (by decide) full 0 0
    (by decide : 0 < 6) (by decide : 0 < 6) old 37 97 0
  change ListSpine.Entry D H g G s at h
  have ok : Allowed D := decide_eq_true (Nat.zero_le _)
  have q : variance D = 1 := by change ((6:ℤ):ℚ) / ((6:ℤ):ℚ) = 1; norm_num
  have cut : (pick D).cut.val = 1 := by rw [pick,q]; exact selected.2.1
  have mem : C ∈ (law D).support := by
    rw [law,RecursiveWidth.full_cut (A := D.A) (v := variance D) cut]
    exact (PMF.mem_support_pure_iff ..).mpr rfl
  have small : (6:ℕ).size ≤ w :=
    (by decide : (6:ℕ).size ≤ 3).trans (Nat.le_add_left ..)
  have data : Fields D w := Fields.of_wire full (Nat.le_add_right ..) small small
  have words : Signed C w := by
    intro x hx j
    obtain rfl := List.mem_singleton.mp hx
    exact Nat.zero_le _
  have loc : Site H (2^r) s.pc P.length v := by rw [pc]; exact site ..
  have room : H+14 ≤ ceiling D H g G (2^r) := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  refine ⟨s,h,pc,num,den,gap,?_⟩
  intro f hf
  have lo : H+14 ≤ f := by omega
  have hi : f ≤ ceiling D H g G (2^r) := by omega
  have ctx := context h C lo
  have bounds := prefix_bounds (D := D) (C := C) h data loc mem words lo hi (ch := f) le_rfl
  have pre := prefix_le ctx bounds
  have inp := switch_inputs (D := D) (C := C) h data loc mem words ctx bounds
  rw [pc] at pre inp
  exact ⟨ctx,pre,inp,advance_le (D := D) (C := C) h ok data mem hi⟩

/-- Signed magnitude is preserved under reindexing, with multiplicity
and signs intact. This is a structural test independent of support. -/
theorem signed_cast :
    let D := instanceData sample 0 0 1 2 33554432
    let C : children D := [fun _ => -7,fun _ => -7,fun _ => 7]
    let hd : 15*D.d ≤ 1 := Nat.zero_le _
    let xs := child (widen hd) D.A (variance D) C
    Edge.FitsTable 3 xs.get ∧ ForestArgs.rowWords xs = [-7,-7,7] := by
  intro D C hd xs
  have words : Signed C 3 := by
    intro x hx j
    simp only [C,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl <;> change (7:ℕ).size ≤ 3 <;> decide
  refine ⟨(words.cast (widen hd)).table,?_⟩
  have q : variance D = 1/16777216 := by
    change ((2:ℤ):ℚ) / ((33554432:ℤ):ℚ) = _
    norm_num
  have dim : SpineLaw.rank D.A (variance D) = 1 := by rw [q]; exact small_cut.2
  have rows (k : ℕ) (e : k = 1) :
      ForestArgs.rowWords ([fun _ => -7,fun _ => -7,fun _ => 7] : SpineLaw.Rows k) = [-7,-7,7] := by
    subst k
    rfl
  exact (OriginalCast.child_words (widen hd) C).trans (rows _ dim)

#print axioms vacant_eq
#print axioms fresh_eq
#print axioms vacant
#print axioms terminal
#print axioms threshold
#print axioms endpoints
#print axioms signed_cast

end CVPRelease.OrigMeter.Boundary
