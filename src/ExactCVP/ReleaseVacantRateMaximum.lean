import ExactCVP.ReleaseVacantRateTree

/-! # Exact evaluation of the old-pointer and counter maxima -/

namespace CVPRelease.VacantRate
open ForestLoop (Batch)
open VacantForest (reserve args bound)

/-- Increasing any of the three ranged words only increases the widths.
The shift by the fixed draw area and route tape is the same at both ends. -/
theorem charge_mono (t : Batch) (len pc : ℕ) {p q i j k l : ℕ}
    (pq : p ≤ q) (ij : i ≤ j) (kl : k ≤ l) :
    (args t p i k).charge len pc ≤ (args t q j l).charge len pc := by
  let a := args t p i k
  let z := args t q j l
  have draw : a.draw.next ≤ z.draw.next := by
    rw [MatrixDraw.Params.next_eq, MatrixDraw.Params.next_eq]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right pq _) _) _
  have stop : a.stop ≤ z.stop := Nat.add_le_add_right draw _
  have peel : a.peelBase ≤ z.peelBase :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right stop _) _) _
  have addr (v : ℕ) : a.peelAddress v ≤ z.peelAddress v := by
    simp only [EmptyTree.Args.peelAddress, PeelRAM.addressRate, RouteKeysRAM.Table.bitCount_eq]
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.size_le_size peel) _) _) _
  have data : a.width ≤ z.width := by
    simp only [EmptyTree.Args.width, RouteKeysRAM.Table.bitCount_eq]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size ij) _) _)
      (Nat.size_le_size kl)) _) (Nat.size_le_size draw)) (Nat.size_le_size stop)
  have window (v : ℕ) : (max a.window.hi v).size ≤ (max z.window.hi v).size :=
    Nat.size_le_size (max_le_max
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left stop _) _) _) le_rfl)
  have ptr : a.p.size ≤ z.p.size := Nat.size_le_size pq
  have old : a.old.size ≤ z.old.size := Nat.size_le_size ij
  have left : a.left.size ≤ z.left.size := Nat.size_le_size kl
  have endBits : a.stop.size ≤ z.stop.size := Nat.size_le_size stop
  change a.charge len pc ≤ z.charge len pc
  rw [EmptyTree.formula, EmptyTree.formula]
  simp only [EmptyTree.polynomial, Nat.pow_eq]
  gcongr <;> first | exact addr _ | exact window _ | exact le_rfl

/-- Each range includes its upper endpoint. Thus the original finite
supremum is exactly one charge, even if the triple is unreachable. -/
theorem bound_eq (t : Batch) (len pc : ℕ) :
    bound t len pc = (args t (t.last (reserve t)) t.slots t.count).charge len pc := by
  unfold bound
  apply le_antisymm
  · refine Finset.sup_le fun p hp => Finset.sup_le fun old ho => Finset.sup_le fun left hl => ?_
    exact charge_mono t len pc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp ho)) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
  · refine le_trans ?_ (Finset.le_sup (f:=fun p => (Finset.range (t.slots+1)).sup fun old =>
      (Finset.range (t.count+1)).sup fun left => (args t p old left).charge len pc)
      (Finset.mem_range.mpr (Nat.lt_succ_self _)))
    refine le_trans ?_ (Finset.le_sup (f:=fun old => (Finset.range (t.count+1)).sup fun left =>
      (args t (t.last (reserve t)) old left).charge len pc)
      (Finset.mem_range.mpr (Nat.lt_succ_self _)))
    exact Finset.le_sup (f:=fun left => (args t (t.last (reserve t)) t.slots left).charge len pc)
      (Finset.mem_range.mpr (Nat.lt_succ_self _))

#print axioms charge_mono
#print axioms bound_eq
end CVPRelease.VacantRate
