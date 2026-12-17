import ExactCVP.ReleasePivotFrontSetup

/-! # Suffix layout and public resource bounds -/

namespace CVPRelease.PivotFront

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open LinftySVP.Algorithm renaming State → RamState, Program → Prog, run → ramRun,
  Memory → Mem, bits → ramBits
open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion (Layout Ports magnitude requiredWidth)
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (Stored)
open Pivot (active pivot)

/-- The live row and the two caller fields read by the entry. The positive
dimension follows already from the cut being a member of Fin n. -/
structure Entry (F src w : ℕ) {n : ℕ} (i : Fin n) (z : Fin (n-i.val) → ℤ) (s : Mem) : Prop where
  nonzero : z ≠ 0
  fits : ∀ j, (z j).natAbs.size ≤ w
  rank : s 240 = n
  cut : s 247 = i.val
  len : s 50 = (n-i.val : ℕ)
  vec : s 51 = F
  mat : s 52 = (F+(n-i.val) : ℕ)
  ptr : s 53 = src
  above : 258 ≤ src
  sep : src + (n-i.val) ≤ F
  row : Edge.RowAt s src z
  clean : Guest.Clean F s

/-- Data width before adding the address allowance in Window.env. -/
def width (n w : ℕ) := 2*(w+1) + (1+n*(w+2)) + 2

def window (F r n w : ℕ) : Window := ⟨258,stop F r n,width n w,by decide⟩

/-- A public step budget using the full dimension for both the scan
and the signed encoding length. -/
def ticks (n w : ℕ) := 7 + (14*n+8 + 64*(1+n*(w+1)+2)^8 + (39*n*n+9*n+7))

/-- The layout is available uniformly for every possible scan result a. -/
def layout {F r a : ℕ} (n w : ℕ) (high : 258 ≤ F) (ha : a ≤ r) :
    Layout (window F r n w) a where
  vec := F
  mat := F+r
  above := high
  separate := Nat.add_le_add_left ha F
  room := (Nat.add_le_add_left (Nat.mul_le_mul ha ha) (F+r)).trans (Nat.le_add_right ..)

theorem block_layout {F r a : ℕ} (n w : ℕ) (high : 258 ≤ F) (ha : a ≤ r) :
    PivotUse.BlockLayout (layout n w high ha) (dst F r) n :=
  ⟨by unfold dst; omega,le_rfl,
    Or.inl ((Nat.add_le_add_left ha F).trans (Nat.le_add_right ..)),
    Or.inl (Nat.add_le_add_left (Nat.mul_le_mul ha ha) (F+r))⟩

variable {F src n w : ℕ} {i : Fin n} {z : Fin (n-i.val) → ℤ} {s u : Mem}

theorem Entry.high (h : Entry F src w i z s) : 258 ≤ F :=
  h.above.trans ((Nat.le_add_right ..).trans h.sep)

def Entry.c5 (h : Entry F src w i z s) : Layout (window F (n-i.val) n w) (active z) :=
  layout n w h.high (Pivot.active_le z)

theorem Entry.block (h : Entry F src w i z s) :
    PivotUse.BlockLayout h.c5 (dst F (n-i.val)) n :=
  block_layout n w h.high (Pivot.active_le z)

theorem Entry.encoded (h : Entry F src w i z s) : C5.zwidth z ≤ 1+n*(w+1) := by
  have sum := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => Nat.add_le_add_right (h.fits j) 1)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at sum
  exact Nat.add_le_add_left (sum.trans (Nat.mul_le_mul_right _ (Nat.sub_le n i.val))) 1

theorem Entry.budget (h : Entry F src w i z s) :
    7 + (PivotUse.scanTicks z + PivotUse.blockTicks n) ≤ ticks n w := by
  have fee := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (Nat.add_le_add_right h.encoded 2) 8)
  rw [PivotUse.block_ticks,PivotUse.scanTicks,C5.arithmeticFee,ticks]
  omega

theorem Entry.magnitude_bits (h : Entry F src w i z s) : (magnitude z).size ≤ w+1 := by
  apply Nat.size_le.mpr
  apply Nat.lt_of_le_pred (by positivity)
  apply max_le
  · exact Nat.le_pred_of_lt (Nat.one_lt_two_pow (by omega))
  · refine Finset.sup_le fun j _ => Nat.le_pred_of_lt ?_
    exact Nat.size_le.mp ((h.fits j).trans (Nat.le_succ _))

theorem Entry.data_width (h : Entry F src w i z s) :
    requiredWidth (n-i.val) (magnitude z) ≤ width n w := by
  have mag := h.magnitude_bits
  have prod := Nat.mul_le_mul (Nat.sub_le n i.val) (Nat.add_le_add_right mag 1)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 mag)
    (Nat.add_le_add_left prod 1)) 2

theorem Entry.wide (h : Entry F src w i z s) :
    requiredWidth (n-i.val) (magnitude z) ≤ ((window F (n-i.val) n w).env 0).width := by
  apply h.data_width.trans
  simp only [Window.env,window]
  omega

/-- The exact input expected by the existing scan at the paid breakpoint. -/
structure Ready (h : Entry F src w i z s) (u : Mem) : Prop where
  header : PivotUse.Header (dst F (n-i.val)) i u
  next : u 239 = stop F (n-i.val) n
  loaded : Pivot.Scan.Loaded h.c5 src u

theorem prepare (h : Entry F src w i z s) :
    Edge.ExactRun (window F (n-i.val) n w) setupText s (evalBlock setupOps s) 7 setupWrites ∧
    Ready h (evalBlock setupOps s) := by
  obtain ⟨run,header,next⟩ := setup_exact (W := window F (n-i.val) n w) h.high le_rfl
    h.rank h.cut h.len h.mat
  refine ⟨run,header,next,h.above,h.sep,?_,?_,?_,?_,?_⟩
  · exact (run.frame _ (by simp [setupWrites])).trans h.len
  · exact (run.frame _ (by simp [setupWrites])).trans h.vec
  · exact (run.frame _ (by simp [setupWrites])).trans h.mat
  · exact (run.frame _ (by simp [setupWrites])).trans h.ptr
  · intro j
    have := h.above
    exact (run.frame _ (by simp [setupWrites]; omega)).trans (h.row j)

#print axioms layout
#print axioms block_layout
#print axioms Entry.budget
#print axioms Entry.wide
#print axioms prepare

end CVPRelease.PivotFront
