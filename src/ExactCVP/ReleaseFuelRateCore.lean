import ExactCVP.ReleaseListFuel
import ExactCVP.ReleaseFinishRate
import ExactCVP.ReleaseGridArgs
import ExactCVP.ReleaseInputBounds

/-!
# A call from the raw scale ports to a checked list

The unused incoming plan field can have any value. Only the plan with the
computed cap is used for the 683-instruction suffix. Both fractions below
retain their actual machine words.
-/

namespace CVPRelease.FuelRate

open Spec (Basis Coeff cvpBits)
open LinftySVP.Algorithm (bits)
open CVPBase.Distance (denominator)
open FinishRate (size_add size_self rowWidth rowWidth_le)

structure Call where
  m : ℕ
  n : ℕ
  plan : CorrSpace.Plan
  A : Basis m n
  t : Fin m → ℚ
  us : List (Coeff n)
  raw : List (Coeff n)
  p : ℕ
  a : ℕ
  d : ℕ
  x : ℕ
  y : ℕ
  b : ℤ
  q : ℤ
  pc : ℕ

theorem matrix_length {m n : ℕ} (A : Basis m n) (t : Fin m → ℚ) :
    CorrFuel.inputLength A ≤ (cvpBits A t).length := by
  rw [CorrFuel.inputLength, GridRAM.fields, Wire.encode_rows_length A, Wire.cvpBits_length]
  omega

namespace Call
variable (c : Call)

noncomputable def scale := (c.x : ℚ) / c.y
def margin := (c.b : ℚ) / c.q
noncomputable def cap := CleanList.cap c.A c.d c.scale
def tail : FinishRate.Call :=
  ⟨c.m,c.n,ListFuel.actual c.plan c.A c.d c.x c.y,c.A,c.t,c.us,c.raw,
    c.a,c.d,c.b,c.q,c.pc+107⟩

abbrev R := c.raw.length
abbrev K := c.us.length
abbrev kept : List (Coeff c.n) := c.tail.survivors
abbrev weight := c.tail.weight
abbrev common := denominator c.A c.t
noncomputable abbrev endAt := c.tail.endAt
noncomputable abbrev dest := CleanSetup.dst c.tail.desc c.kept.length c.n
noncomputable abbrev price :=
  ListFuel.price c.plan c.A c.t c.us c.raw c.p c.a c.d c.x c.y c.b c.q c.pc
noncomputable abbrev front := ListFuel.cost c.A c.t c.p c.a c.d c.x c.y c.b c.q c.pc

/-- The ordered result of the ID implementation, including the rejection case. -/
noncomputable def result := CleanList.programByIds c.A c.t c.scale c.margin c.d c.a c.us c.raw

theorem result_eq :
    c.result = Lists.finish c.A c.t c.scale c.margin c.d c.a c.us c.raw := by
  rw [result, CleanList.programByIds_eq, CleanList.program_eq]

theorem tail_eq : c.tail.out c.scale = c.result := c.result_eq.symm

theorem price_eq : c.price = c.front + c.tail.price := rfl

theorem bounded : c.result.length ≤ 2^(c.a+18*c.d) ∧
    (c.result.map CVP.NearTable.parity).Nodup := by
  rw [result, CleanList.programByIds_eq]
  exact ⟨CleanList.program_length .., CleanList.program_parity ..⟩

theorem subset : c.result ⊆ c.kept :=
  CorrectLength.sub c.A c.t c.margin c.a c.d c.kept

theorem lengths : c.result.length ≤ c.kept.length ∧ c.kept.length ≤ c.R := by
  refine ⟨?_, List.length_filterMap_le ..⟩
  have count : (CleanList.representatives c.A c.t c.kept).length ≤ c.kept.length := by
    rw [← (Represent.canonical c.A c.t).count c.kept]
    exact Represent.ids_le _
  rw [result, CleanList.programByIds_eq]
  change (CleanList.checked c.a c.d (CleanList.trim c.A c.t c.margin
    (CleanList.representatives c.A c.t c.kept))).length ≤ _
  unfold CleanList.checked
  split
  · apply Nat.le_trans _ count
    unfold CleanList.trim
    split
    · exact Nat.zero_le _
    · exact List.length_filter_le ..
  · exact Nat.zero_le _

theorem coords :
    rowWidth c.result ≤ max (rowWidth c.raw) (rowWidth c.us) + c.cap.size + 1 := by
  rw [rowWidth_le, ← FinishRate.inputWidth_eq, Nat.add_assoc]
  intro x hx i
  exact ((CorrPass.coordinate_width c.A c.t c.us c.raw c.cap).2 x (c.subset hx) i).trans
    (Nat.add_le_add_left (CorrPass.displacement_size _) _)

theorem cursor :
    c.endAt = c.plan.free + FinishRate.cells c.m c.n c.R c.K c.kept.length ∧
    c.endAt ≤ c.plan.free + FinishRate.cells c.m c.n c.R c.K c.R ∧
    c.endAt.size ≤ max c.plan.free.size (FinishRate.cellBits c.m c.n c.R.size c.K.size) + 1 :=
  ⟨c.tail.end_eq,c.tail.end_le,c.tail.end_size⟩

/-- The final table has a slot per survivor even if the gate emits no rows.
Zero-column tables can have a nonzero count and no occupied words. -/
theorem capacity :
    c.plan.free ≤ c.dest ∧ c.dest + c.result.length*c.n ≤ c.endAt ∧
    c.endAt = c.dest + c.kept.length*c.n := by
  have free : c.plan.free ≤ c.tail.desc.free := by
    change c.plan.free ≤ c.tail.p.stop c.m c.n c.K c.R
    rw [FinishRate.stop_eq]
    exact Nat.le_add_right ..
  refine ⟨free.trans ?_,Nat.add_le_add_left (Nat.mul_le_mul_right _ c.lengths.1) _,rfl⟩
  simp only [dest, CleanSetup.dst, CleanSetup.params, CleanSetup.bases, Nat.add_assoc]
  exact Nat.le_add_right ..

end Call

/-- Time allowance for the Euclidean reduction and the five word copies.
The input argument bounds each dimension and each *bit length* separately. -/
def frontUnit (w : ℕ) :=
  CorrFuel.timeBudget w w w w (w+w) w w + (28 + Nat.pow (w+w+w+w+12) 2)*5

def unit (w : ℕ) := frontUnit w + FinishRate.unit w

structure Small (c : Call) (w : ℕ) : Prop where
  suffix : FinishRate.Small c.tail.p c.A c.t c.us c.raw c.a c.d c.b c.q (c.pc+107) w
  source : c.p.size ≤ w
  x : c.x.size ≤ w
  y : c.y.size ≤ w

variable {w : ℕ} {c : Call}

theorem Small.front (h : Small c w) : c.front ≤ frontUnit w := by
  have m := h.suffix.rows
  have n := h.suffix.cols
  have g := (matrix_length c.A c.t).trans h.suffix.wire
  have d := h.suffix.depth
  have xy := Nat.add_le_add h.x h.y
  have pc := (Nat.size_le_size (Nat.le_add_right c.pc 107)).trans h.suffix.site
  have p := h.source
  have common := (Twice.denominator_bits c.A c.t).trans h.suffix.wire
  have a := h.suffix.allowance
  have b := h.suffix.num
  have q := h.suffix.den
  rw [Call.front, ListFuel.cost, frontUnit, DenomRAM.addrLen_eq, DenomRAM.addrLen_eq]
  apply Nat.add_le_add
  · change CorrFuel.timeBudget _ _ _ _ _ c.p.size c.pc.size ≤ _
    unfold CorrFuel.timeBudget CorrFuel.charge CorrFuel.width
    rw [CorrFuel.ticks_eq, CorrFuel.ticks_eq]
    gcongr
  · change (28 + Nat.pow (c.a.size+c.common.size+c.b.natAbs.size+c.q.natAbs.size+12) 2)*5 ≤ _
    unfold Call.common
    simp only [Nat.pow_eq]
    gcongr

theorem Small.price (h : Small c w) : c.price ≤ c.weight * unit w := by
  have pos : 0 < c.weight := (Nat.succ_pos _).trans_le c.tail.counters.1
  rw [Call.price_eq,unit,Nat.mul_add]
  exact Nat.add_le_add (h.front.trans (Nat.le_mul_of_pos_left _ pos)) h.suffix.price

theorem unit_mono : Monotone unit := by
  intro a b le
  apply Nat.add_le_add _ (FinishRate.unit_mono le)
  unfold frontUnit CorrFuel.timeBudget CorrFuel.charge CorrFuel.width
  rw [CorrFuel.ticks_eq, CorrFuel.ticks_eq]
  simp only [Nat.pow_eq]
  gcongr

open CVP.Parameters (Cost HasRate)
open LinkRate (mul_zero_rate const_rate scale_rate)

theorem frontUnit_rate {X : Cost} (h : HasRate X 0) :
    HasRate (fun n L => frontUnit (X n L)) 0 := by
  have two := mul_zero_rate h h
  have three := mul_zero_rate two h
  have wide := (((h.add h).add (scale_rate 2 ((const_rate 1).add three))).add h).add (h.add h)
  have addr := ((h.add (scale_rate 3 two)).add h).add (const_rate 106)
  have z := ((wide.add (const_rate 4)).add addr).add (const_rate 3)
  have step := ((const_rate 1).add (scale_rate 3 addr)).add (mul_zero_rate z z)
  have ticks := ((((const_rate 75).add (scale_rate 9 two)).add (scale_rate 7 three)).add
    (scale_rate 7 h)).add (scale_rate 19 (h.add h))
  have port := (((h.add h).add h).add h).add (const_rate 12)
  simp only [frontUnit,CorrFuel.timeBudget,CorrFuel.charge,CorrFuel.ticks_eq,Nat.pow_eq,sq]
  exact (mul_zero_rate step ticks).add (mul_zero_rate
    ((const_rate 28).add (mul_zero_rate port port)) (const_rate 5))

theorem unit_rate {X : Cost} (h : HasRate X 0) :
    HasRate (fun n L => unit (X n L)) 0 :=
  (frontUnit_rate h).add (FinishRate.unit_rate h)

#print axioms Call.tail
#print axioms Call.result
#print axioms Call.result_eq
#print axioms Call.lengths
#print axioms Call.coords
#print axioms Call.capacity
#print axioms frontUnit
#print axioms unit
#print axioms Small.price
#print axioms unit_rate

end CVPRelease.FuelRate
