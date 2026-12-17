import ExactCVP.ReleaseVacantRateSpace

/-! # A single polynomial for all three finite maxima -/

namespace CVPRelease.VacantRate
open ForestArgs (Args)
open ForestLoop (Batch)
open VacantForest (reserve args bound)
open ScalarBounds (size_add)

/-- Common upper bound for the width arguments of the physical price. -/
def width (b : ℕ) := 100 * scale b

def treeUnit (b : ℕ) :=
  let w := width b
  EmptyTree.polynomial (16*b) (depth b) (stride b) w w w w w w w w w w w w w

variable {b : ℕ}

theorem polynomial_le {n j L W p pc drawPC endPC host lo hi old left batch peel free : ℕ}
    (hn : n ≤ 16*b) (hj : j ≤ depth b) (hl : L ≤ stride b)
    (hw : W ≤ width b) (hp : p ≤ width b) (hc : pc ≤ width b)
    (hd : drawPC ≤ width b) (he : endPC ≤ width b) (hh : host ≤ width b)
    (hlo : lo ≤ width b) (hhi : hi ≤ width b) (ho : old ≤ width b)
    (hr : left ≤ width b) (ha : batch ≤ width b) (hk : peel ≤ width b)
    (hf : free ≤ width b) :
    EmptyTree.polynomial n j L W p pc drawPC endPC host lo hi old left batch peel free ≤
      treeUnit b := by
  simp only [treeUnit, EmptyTree.polynomial, Nat.pow_eq]
  gcongr

/-- Even an endpoint in the outer range can be used as a hypothetical start.
This estimate permits a whole extra tree beyond that endpoint. -/
theorem peelBase_le (t : Batch) (p old left : ℕ) :
    (args t p old left).peelBase ≤ p + reserve t := by
  rw [EmptyTree.Args.peelBase, EmptyTree.Args.pathBase, EmptyTree.Args.stop,
    ZeroMarks.stop, MatrixDraw.Params.next_eq]
  simp only [EmptyTree.Args.tapeLen, EmptyTree.Args.stride,
    MatrixDraw.Params.area, MatrixDraw.Params.rows, MatrixDraw.Params.cells,
    MatrixDraw.Params.n, args, EmptyTree.Args.n, reserve, Batch.n]
  omega

theorem shifted {pc k : ℕ} (h : pc.size ≤ b) (hk : k ≤ 2048) :
    (pc+k).size ≤ b+13 := by
  have w := (Nat.size_le_size hk).trans (by decide : (2048:ℕ).size ≤ 12)
  exact size_add (Nat.le_trans h (Nat.le_add_right ..)) (w.trans (Nat.le_add_left ..))

theorem max_bits {p q : ℕ} (hp : p.size ≤ b) (hq : q.size ≤ b) :
    (max p q).size ≤ b := by
  rcases max_choice p q with h|h <;> rw [h] <;> assumption

variable {x : Args} {len pc p old left : ℕ}

/-- The price depends on the three varying words only through widths.
These hypotheses also allow triples that cannot occur on a physical path. -/
theorem charge_of_bits (h : Bounds x b) (hl : len.size ≤ b) (hc : pc.size ≤ scale b)
    (hp : p.size ≤ 27*scale b+1) (ho : old.size ≤ 23*scale b)
    (hr : left.size ≤ 4*scale b) :
    (args (Batch.fromArgs x) p old left).charge len pc ≤
      (x.arrivals+x.cap+1)*treeUnit b := by
  let a := args (Batch.fromArgs x) p old left
  have large : 40 ≤ scale b := Nat.le_add_right ..
  have bs : b ≤ scale b := by unfold scale; omega
  have d : a.d.size ≤ scale b := (Setup.size_self _).trans (h.split.trans bs)
  have r : a.r.size ≤ scale b := (Setup.size_self _).trans
    ((Nat.sub_le x.l (15*x.d)).trans (h.current.trans bs))
  have j : a.j.size ≤ scale b := x.depth_bits.trans h.scale_le
  have u : a.u.size ≤ 4*scale b := h.arrivals_bits
  have base : a.base.size ≤ scale b := h.pointer.trans bs
  have n : a.n.size ≤ 2*scale b := h.rank_bits
  have quota : a.B.size ≤ 19*scale b := h.cap_bits
  have peel : a.peelBase.size ≤ 27*scale b+2 :=
    (Nat.size_le_size (peelBase_le _ _ _ _)).trans
      (size_add hp (h.reserve_bits.trans (by omega)))
  have stop : a.stop.size ≤ 27*scale b+2 := by
    apply (Nat.size_le_size _).trans peel
    unfold EmptyTree.Args.peelBase EmptyTree.Args.pathBase
    omega
  have draw := (Nat.size_le_size a.stop_ge).trans stop
  have data : a.width ≤ width b := by
    simp only [EmptyTree.Args.width, RouteKeysRAM.Table.bitCount_eq, width]
    have o : a.old.size ≤ 23*scale b := ho
    have l : a.left.size ≤ 4*scale b := hr
    omega
  have window : a.window.hi.size ≤ width b := by
    change (258+a.stop+a.n+a.u).size ≤ _
    have c : (258:ℕ).size ≤ 27*scale b+2 :=
      (by decide : (258:ℕ).size ≤ 9).trans (by omega)
    exact (size_add (size_add (size_add c stop) (n.trans (by omega)))
      (u.trans (by omega))).trans (by unfold width; omega)
  have addr (i : ℕ) (hi : i.size ≤ width b) : (max a.window.hi i).size ≤ width b :=
    max_bits window hi
  have offset (k : ℕ) (hk : k ≤ 2048) : (pc+k).size ≤ width b :=
    (shifted hc hk).trans (by unfold width; omega)
  have peelCost (i : ℕ) (hi : i.size ≤ scale b+13) : a.peelAddress i ≤ width b := by
    simp only [EmptyTree.Args.peelAddress, PeelRAM.addressRate,
      RouteKeysRAM.Table.bitCount_eq, width]
    omega
  change a.charge len pc ≤ (a.u+a.B+1)*treeUnit b
  rw [EmptyTree.formula]
  refine Nat.mul_le_mul_left _ (polynomial_le h.rank_le h.depth_le h.stride_le data
    (hp.trans ?_) (addr _ (offset 8 (by decide))) (offset 8 (by decide))
    (addr _ (offset 135 (by decide))) (hl.trans ?_) (u.trans ?_)
    (peelCost _ (shifted hc (by decide))) (ho.trans ?_) (hr.trans ?_) (stop.trans ?_)
    (peelCost _ ?_) (peelCost _ ?_))
  all_goals first
    | rw [Nat.add_assoc]; exact shifted hc (by decide)
    | exact (by decide : (0:ℕ).size ≤ 13).trans (Nat.le_add_left ..)
    | unfold width; omega

theorem charge_le (h : Bounds x b) (hl : len.size ≤ b) (hc : pc.size ≤ scale b)
    (hp : p ≤ (Batch.fromArgs x).last (reserve (Batch.fromArgs x)))
    (ho : old ≤ x.slots) (hr : left ≤ x.reps) :
    (args (Batch.fromArgs x) p old left).charge len pc ≤
      (x.arrivals+x.cap+1)*treeUnit b :=
  charge_of_bits h hl hc ((Nat.size_le_size hp).trans h.last_bits)
    ((Nat.size_le_size ho).trans h.slots_bits) ((Nat.size_le_size hr).trans h.count_bits)

/-- Uniform over every entry of the original nested suprema, including
the three upper endpoints and the triple of zeroes. -/
theorem bound_le (h : Bounds x b) (hl : len.size ≤ b) (hc : pc.size ≤ scale b) :
    bound (Batch.fromArgs x) len pc ≤ (x.arrivals+x.cap+1)*treeUnit b := by
  unfold bound
  refine Finset.sup_le fun p hp => Finset.sup_le fun old ho => Finset.sup_le fun left hr => ?_
  exact charge_le h hl hc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp ho)) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))

#print axioms treeUnit
#print axioms polynomial_le
#print axioms peelBase_le
#print axioms charge_of_bits
#print axioms bound_le
end CVPRelease.VacantRate
