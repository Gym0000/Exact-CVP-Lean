import ExactCVP.ReleasePivotUseTests

/-!
# Executing the physical read, with identity outside the resident square
-/

namespace CVPRelease.PivotUse

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
local notation "widthOf" => LinftySVP.Algorithm.bits
local notation "Mem" => LinftySVP.Algorithm.Memory
open Edge (FitsTable TableAt)

namespace Read
variable {W : Window} {p n i a r j b : ℕ} {s : Mem}

theorem old_run (sp : Space W p n n) (ha : i+a ≤ n) (hr : inside i a r)
    (diff : s 84 = (i:ℤ)+a-r) (one : s 79 = 1) :
    Runs W (.atom (.sub 89 84 79)) s 1 {89} (fun u => u 89 = (i+a-r-1 : ℕ)) := by
  have room := Grid.room sp
  have lim := sp.cols
  unfold inside at hr
  apply Runs.atom
  · intro x; simp [Named.Op.lower]
  · have uw : widthOf ((i:ℤ)+a-r) ≤ (W.env 0).width := signed (by omega)
    have ow := address_word (w := W) (i := 1) (by omega)
    simp at ow
    simp [safeOp,Named.Op.lower,LinftySVP.Algorithm.Structured.Op.instruction,memoryAddresses,operands,diff,one]
    omega
  · simp [Named.Op.lower,LinftySVP.Algorithm.Structured.Op.writeAddress]
  · simp [Named.Op.lower,LinftySVP.Algorithm.Structured.Op.eval,diff,one]
    omega

theorem active_run (sp : Space W p n n) (ha : i+a ≤ n) (hr : inside i a r) (hj : inside i a j)
    (high : 257 < b) (top : b+a*a ≤ W.hi) (rank : s 50 = a) (base : s 52 = b)
    (one : s 79 = 1) (col : s 78 = j) (h : Tested i a r j s)
    (hw : widthOf (s (location b i a r j)) ≤ (W.env 0).width) :
    Runs W readActive s 9 scratch (fun u => u 80 = s (location b i a r j)) := by
  have sub : {ctl,88} ∪ ({89} ∪ {90,80}) ⊆ scratch := by
    intro x hx
    simp [scratch] at hx ⊢
    omega
  refine widen (t := 4+(1+4)) ?_ sub le_rfl
  apply (column_run sp ha hj h col).seq
  intro u fu cy
  apply (old_run sp ha hr ((fu 84 (by decide)).trans h.rowHi)
    ((fu 79 (by decide)).trans one)).seq
  intro v fv rx
  let x : Fin a := ⟨i+a-r-1, by unfold inside at hr; omega⟩
  let y : Fin a := ⟨if j = i then 0 else i+a-j, by unfold inside at hj; split <;> omega⟩
  have eq : v (addr b a x.val y.val) = s (location b i a r j) := by
    have big : 257 < addr b a x.val y.val := by unfold addr; omega
    exact (fv _ (by simp; omega)).trans (fu _ (by simp [show ctl = 256 from rfl]; omega))
  have read := fetch_run 80 52 50 89 88 x y (by decide) (by decide) high top
    ((fv 52 (by decide)).trans ((fu 52 (by decide)).trans base))
    ((fv 50 (by decide)).trans ((fu 50 (by decide)).trans rank))
    rx ((fv 88 (by decide)).trans cy) (by rw [eq]; exact hw)
  exact read.result fun _ _ out => out.trans eq

theorem select_run (sp : Space W p n n) (ha : i+a ≤ n) (hr : r < n) (hj : j < n)
    (high : 257 < b) (top : b+a*a ≤ W.hi) (rank : s 50 = a) (base : s 52 = b)
    (one : s 79 = 1) (col : s 78 = j) (h : Tested i a r j s)
    (hw : widthOf (value s b i a r j) ≤ (W.env 0).width) :
    Runs W select s (9+3+3+3+3) scratch (fun u => u 80 = value s b i a r j) := by
  have room := Grid.room sp
  have lim := sp.cols
  have ctrl : ctl ∈ scratch := by simp [scratch]
  have ne : 80 ≠ ctl := by decide
  have diag {t : ℕ} (ht : 4 ≤ t) (off : ¬(inside i a r ∧ inside i a j)) :
      Runs W diagonal s t scratch (fun u => u 80 = value s b i a r j) := by
    simp only [value,off,ite_false]
    exact widen (diagonal_run sp hr hj h.square) (Finset.Subset.refl _) ht
  apply branch ⟨82,by decide⟩ (signed (by rw [h.rowLo]; omega)) room ctrl ne
  case no =>
    intro off
    rw [h.rowLo] at off
    exact diag (by decide) (by unfold inside; omega)
  intro rlo
  rw [h.rowLo] at rlo
  apply branch ⟨83,by decide⟩ (signed (by rw [h.colLo]; omega)) room ctrl ne
  case no =>
    intro off
    rw [h.colLo] at off
    exact diag (by decide) (by unfold inside; omega)
  intro jlo
  rw [h.colLo] at jlo
  apply branch ⟨84,by decide⟩ (signed (by rw [h.rowHi]; omega)) room ctrl ne
  case no =>
    intro off
    rw [h.rowHi] at off
    exact diag (by decide) (by unfold inside; omega)
  intro rhi
  rw [h.rowHi] at rhi
  apply branch ⟨85,by decide⟩ (signed (by rw [h.colHi]; omega)) room ctrl ne
  case no =>
    intro off
    rw [h.colHi] at off
    exact diag (by decide) (by unfold inside; omega)
  intro jhi
  rw [h.colHi] at jhi
  have on : inside i a r ∧ inside i a j := by unfold inside; omega
  simp only [value,on] at hw ⊢
  exact active_run sp ha on.1 on.2 high top rank base one col h hw

theorem same_value {u : Mem} (high : 257 < b) (fr : SameOutside scratch s u) :
    value u b i a r j = value s b i a r j := by
  unfold value
  split
  · exact fr _ (by simp [scratch,location,addr,show ctl = 256 from rfl]; omega)
  · rfl

theorem run (sp : Space W p n n) (ha : i+a ≤ n) (hr : r < n) (hj : j < n)
    (high : 257 < b) (top : b+a*a ≤ W.hi) (rank : s 50 = a) (base : s 52 = b)
    (one : s 79 = 1) (row : s 76 = r) (col : s 78 = j) (cut : s 201 = i)
    (hw : widthOf (value s b i a r j) ≤ (W.env 0).width) :
    Runs W code s cost scratch (fun u => u 80 = value s b i a r j) := by
  apply (test_run sp ha hr hj rank cut row col one).seq_same
  intro u fr h
  have eq := same_value (i := i) (a := a) (r := r) (j := j) high fr
  rw [← eq] at hw ⊢
  exact select_run sp ha hr hj high top ((fr 50 (by decide)).trans rank)
    ((fr 52 (by decide)).trans base) ((fr 79 (by decide)).trans one)
    ((fr 78 (by decide)).trans col) h hw

#print axioms active_run
#print axioms run
end Read
end CVPRelease.PivotUse
