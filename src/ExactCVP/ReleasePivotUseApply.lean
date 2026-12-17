import ExactCVP.ReleasePivotUseProduct

/-!
# Applying the materialized block to a cleared rectangular basis
-/

namespace CVPRelease.PivotUse

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
local notation "widthOf" => LinftySVP.Algorithm.bits
local notation "Mem" => LinftySVP.Algorithm.Memory
open Edge (FitsTable TableAt)

open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion (Layout Ports magnitude requiredWidth)
open Pivot (active input pivot readPivot)
variable {W : Window} {p q d m n w : ℕ} {s u : Mem}
    {i : Fin n} {z : Fin (n-i.val) → ℤ} {l : Layout W (active z)}
    {X : Matrix (Fin m) (Fin n) ℤ} {B : Spec.Basis m n} {D : ℚ}

/-- Registers shared by the two calls. 203 is the row count, 204 the
input rectangle, 205 the result. Both calls use the same column count. -/
structure Args (q p d m : ℕ) (i : Fin n) (s : Mem) : Prop where
  header : Header p i s
  rows : s 203 = m
  left : s 204 = q
  dst : s 205 = d

structure ApplyLayout {a : ℕ} (l : Layout W a) (q p d m n : ℕ) : Prop where
  block : BlockLayout l p n
  mul : MulLayout W q p d m n
  apartLeft : apart q (m*n) p (n*n)

def applyText : Text := .seq blockText mulText
def applyTicks (m n : ℕ) := blockTicks n + mulTicks m n
noncomputable def applyWrites (p d m n : ℕ) := area p n n ∪ area d m n

/-- An entrywise equality with an arbitrary common scale. -/
def Scaled (D : ℚ) (B : Spec.Basis m n) (X : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ r j, (X r j : ℚ) = D * B r j

theorem scaled_update (scaled : Scaled D B X) (i : Fin n) (C : Tiny.Change (n-i.val)) :
    Scaled D (FlagStep.update B i C) (X * FlagStep.block i C) := by
  intro r j
  rw [FlagStep.update_coordinates,Matrix.mul_apply,Matrix.mul_apply,Int.cast_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Int.cast_mul,scaled r k,mul_assoc]
    rfl

theorem Args.after_block (h : Args q p d m i s) (lay : ApplyLayout l q p d m n)
    (fr : SameOutside (area p n n) s u) : MulHeader q p d m n u := by
  have keep (x : ℕ) (lo : 99 < x) (hi : x < 256) := fr x (Grid.outside lay.block.space lo hi)
  have out := h.header.keep lay.block fr
  exact ⟨out.dim,out.dst,(keep 203 (by decide) (by decide)).trans h.rows,
    (keep 204 (by decide) (by decide)).trans h.left,(keep 205 (by decide) (by decide)).trans h.dst⟩

/-- The final memory retains the rectangular input and the block itself.
The product buffer may reuse C5 storage, which has had its last read. -/
theorem apply_run (lay : ApplyLayout l q p d m n) (h : Args q p d m i s)
    (port : Ports l (input z) s) (st : Stored s l.mat (C5.completion (input z)))
    (hz : z ≠ 0) (left : TableAt s q X) (hx : FitsTable w X)
    (wide : productWidth n w (pivotWidth z) ≤ (W.env 0).width) :
    Runs W applyText s (applyTicks m n) (applyWrites p d m n)
      (Multiplied q p d w (pivotWidth z) X (FlagStep.block i (pivot z))) := by
  have cap : pivotWidth z ≤ (W.env 0).width := by unfold productWidth at wide; omega
  apply (block_run lay.block h.header port st hz cap).seq
  intro v fr blockOut
  have inputX := keep_table (A := X) left lay.mul.leftHigh lay.apartLeft fr
  exact mul_run lay.mul ⟨h.after_block lay fr,inputX,blockOut.stored⟩ hx blockOut.fits wide

structure Updated (q p d w : ℕ) (D : ℚ) (B : Spec.Basis m n)
    (X : Matrix (Fin m) (Fin n) ℤ) (i : Fin n) (z : Fin (n-i.val) → ℤ) (u : Mem) : Prop where
  product : Multiplied q p d w (pivotWidth z) X (FlagStep.block i (pivot z)) u
  scaled : ∀ r j, (u (addr d n r.val j.val) : ℚ) = D * FlagStep.update B i (pivot z) r j
  unit : IsUnit (FlagStep.block i (pivot z)).det

theorem update_run (lay : ApplyLayout l q p d m n) (h : Args q p d m i s)
    (port : Ports l (input z) s) (st : Stored s l.mat (C5.completion (input z)))
    (hz : z ≠ 0) (left : TableAt s q X) (hx : FitsTable w X) (scaled : Scaled D B X)
    (wide : productWidth n w (pivotWidth z) ≤ (W.env 0).width) :
    Runs W applyText s (applyTicks m n) (applyWrites p d m n) (Updated q p d w D B X i z) := by
  apply (apply_run lay h port st hz left hx wide).result
  intro v _ out
  refine ⟨out,?_,by rw [FlagStep.block_det]; exact Pivot.pivot_unit z⟩
  intro r j
  rw [addr,out.stored r j]
  exact scaled_update scaled i (pivot z) r j

open LinftySVP.Algorithm renaming State → RamState, Program → Prog, run → ramRun
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

theorem update_placed {P : Prog} {x : RamState}
    (lay : ApplyLayout l q p d m n) (h : Args q p d m i x.mem)
    (port : Ports l (input z) x.mem) (st : Stored x.mem l.mat (C5.completion (input z)))
    (hz : z ≠ 0) (left : TableAt x.mem q X) (hx : FitsTable w X) (scaled : Scaled D B X)
    (wide : productWidth n w (pivotWidth z) ≤ (W.env 0).width)
    (live : x.halted = false) (here : At P x.pc (fragment ctl (lowered applyText) x.pc)) :
    ∃ y k, Returned W P x y applyText k (applyTicks m n) (applyWrites p d m n)
      (Updated q p d w D B X i z) :=
  place (update_run lay h port st hz left hx scaled wide) live here

theorem apply_coinFree : RSA.Machine.Primitives.coinFree (lowered applyText) = true :=
  coinFree_seq block_coinFree mul_coinFree

#print axioms applyText
#print axioms scaled_update
#print axioms apply_run
#print axioms update_run
#print axioms update_placed
end CVPRelease.PivotUse
