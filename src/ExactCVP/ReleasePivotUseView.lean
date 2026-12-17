import ExactCVP.ReleasePivot
import ExactCVP.ReleaseFlagStep
import ExactCVP.ReleaseGramActual
import ExactCVP.ReleaseScoreRAM

/-!
# Scalar specification of the pivot reader

Both indices are in the full coordinate system. Only the active square
refers to memory. Its first column has a different rule from its first row.
-/

namespace CVPRelease.PivotUse

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis.Columns (addr Stored)
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (FitsTable TableAt)

open LinftySVP.Layered.Main.Impl.ReduceBasis
open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion
  (stage initial next stage_succ stage_last rowWidth rowWidth_succ magnitude entryMagnitude)
open Pivot (active input)

variable {n a : ℕ}

def inside (i a r : ℕ) : Prop := i ≤ r ∧ r < i + a

instance (i a r : ℕ) : Decidable (inside i a r) := inferInstanceAs (Decidable (_ ∧ _))

def location (b i a r j : ℕ) : ℕ :=
  addr b a (i+a-r-1) (if j = i then 0 else i+a-j)

def value (s : ℕ → ℤ) (b i a r j : ℕ) : ℤ :=
  if inside i a r ∧ inside i a j then s (location b i a r j)
  else if r = j then 1 else 0

theorem location_eq (b : ℕ) (i : ℕ) (r j : Fin a) :
    location b i a (i+r.val) (i+j.val) =
      addr b a (GS.oldOrder r).val (GS.newOrder j).val := by
  rw [location, GS.oldOrder_val, GS.newOrder_val]
  congr 1
  · omega
  · split <;> split <;> omega

theorem location_valid {b i r j : ℕ} (hr : inside i a r) (hj : inside i a j) :
    ∃ x y : Fin a, location b i a r j = addr b a x.val y.val := by
  unfold inside at hr hj
  let x : Fin a := ⟨r-i, by omega⟩
  let y : Fin a := ⟨j-i, by omega⟩
  refine ⟨GS.oldOrder x, GS.newOrder y, ?_⟩
  simpa only [x,y,Nat.add_sub_of_le hr.1,Nat.add_sub_of_le hj.1] using location_eq b i x y

theorem view (s : ℕ → ℤ) (i r j : Fin n) :
    FlagStep.block i (Pivot.readPivot (n-i.val) s) r j =
      value s (s 52).toNat i.val (s 50).toNat r.val j.val := by
  unfold FlagStep.block Pivot.readPivot Pivot.restore Pivot.extend Pivot.reorder
    ChartBasis.concat Tiny.unitEntry value inside
  have old {d} (x : Fin d) : (GS.oldOrder.toFun x).val = d - 1 - x.val := GS.oldOrder_val x
  have new {d} (x : Fin d) : (GS.newOrder.toFun x).val = if x.val = 0 then 0 else d - x.val := GS.newOrder_val x
  simp only [Fin.ext_iff, old, new, location]
  split_ifs <;> first | rfl | omega | (congr 2 <;> omega)

private theorem bezout_bound (g b : ℤ) {K : ℕ} (hg : g.natAbs ≤ K) (hb : b.natAbs ≤ K)
    (one : 1 ≤ K) : (Int.gcdA g b).natAbs ≤ K ∧ (Int.gcdB g b).natAbs ≤ K := by
  let W : Window := ⟨258, 258, K.size, by decide⟩
  let s := ((0 : LinftySVP.Algorithm.Memory).update 20 g).update 21 b
  obtain ⟨_,_,_,_,_,_,u,v,hu,hv⟩ := Bezout.run (w := W) (m := s) g b K
    (by simp [s,Finsupp.update_apply]) (by simp [s]) hg hb one (by change 256 < 258; decide)
    (by simp [W,Window.env]; omega)
  exact ⟨u ▸ hu, v ▸ hv⟩

/-- Bit bound on the intermediate completion after the first k columns. -/
theorem stage_bound (x : Fin a → ℤ) (o : Fin a) {k : ℕ} (hk : k ≤ a) :
    (stage x o k).1.natAbs ≤ magnitude x ∧
    ∀ r j, LinftySVP.Algorithm.bits ((stage x o k).2 r j) ≤ rowWidth k (magnitude x) := by
  induction k with
  | zero =>
    simp only [stage, List.take_zero, List.foldl_nil, initial, Int.natAbs_natCast]
    refine ⟨entryMagnitude x o, fun r j => ?_⟩
    split_ifs <;> simp only [rowWidth, zero_mul, add_zero] <;> decide
  | succ k ih =>
    let t : Fin a := ⟨k,hk⟩
    obtain ⟨ha,hA⟩ := ih (by omega)
    rw [stage_succ x o t, ← rowWidth_succ]
    unfold next
    split
    · exact ⟨ha,fun r j => (hA r j).trans (by omega)⟩
    next h =>
      have nz := (not_or.mp h).2
      let g := (stage x o k).1
      let b := x t
      let d : ℤ := Int.gcd g b
      have hb := entryMagnitude x t
      obtain ⟨hu,hv⟩ := bezout_bound g b ha hb (le_max_left ..)
      have cf : ColumnPair.Bounded (g/d) (b/d) (Int.gcdA g b) (Int.gcdB g b)
          (magnitude x).size :=
        ⟨Nat.size_le_size ((Int.natAbs_ediv_le_natAbs _ _).trans ha),
         Nat.size_le_size ((Int.natAbs_ediv_le_natAbs _ _).trans hb),
         Nat.size_le_size hu, Nat.size_le_size hv⟩
      refine ⟨(Nat.gcd_le_right _ (Int.natAbs_pos.mpr nz)).trans hb, fun r j => ?_⟩
      obtain ⟨u,v⟩ := ColumnPair.valueBounds (hA r o) (hA r t) cf
      dsimp only [Columns.mix]
      split
      · exact u
      split
      · exact v
      · exact (hA r j).trans (by omega)

def pivotWidth (z : Fin n → ℤ) := rowWidth (active z) (magnitude z)

theorem completion_width {z : Fin n → ℤ} (hz : z ≠ 0) :
    FitsTable (pivotWidth z) (C5.completion (input z)) := by
  have pos := Pivot.active_pos hz
  have h := (stage_bound (input z) ⟨0,pos⟩ le_rfl).2
  rw [stage_last, Pivot.magnitude_input] at h
  exact h

#print axioms location
#print axioms value
#print axioms view
#print axioms completion_width
end CVPRelease.PivotUse
