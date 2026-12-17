import ExactCVP.ReleaseKernelFeeRun

/-! # Two successive orientations and a propagated address width -/

namespace CVPRelease.KernelFee

open CVP.Parameters (Schedule Cost HasRate Fits gamma)
open LinftySVP.Algorithm (Program State)
open GroupGate (Data Input)
open GroupKernel (growth price)
open LinkRate (scale_rate)

variable {m n w pc len b B K L : ℕ} {D E : Data m n} {P Z : Program} {s z : State}

theorem GrowthSizes.mono (d : GrowthSizes D w b) (le : b ≤ B) : GrowthSizes D w B :=
  ⟨d.rows.trans le, d.words.trans le, d.left.trans le, d.right.trans le⟩

theorem Sizes.mono (d : Sizes D w pc len b) (le : b ≤ B) : Sizes D w pc len B :=
  ⟨d.toGrowthSizes.mono le, d.rank.trans le, d.pointer.trans le, d.site.trans le,
    d.host.trans le⟩

/-- Time uses the larger width after the first orientation. Both
allocations still use the original scalar bounds. -/
def pairWidth (n b : ℕ) := growthBits n b + 1

theorem pairWidth_rate {B : Cost} (hb : HasRate B 0) :
    HasRate (fun n L => pairWidth n (B n L)) 0 := by
  simpa only [G_size, pairWidth] using G_size_rate hb

theorem pairWidth_ge (n b : ℕ) : b ≤ pairWidth n b := by
  unfold pairWidth growthBits
  omega

/-- Only the lengths need to swap. The lists, states, placements and
other data may be unrelated. The second call can reclaim space. -/
theorem pair (d : Sizes D w s.pc P.length b) (eq : E.c = D.c)
    (left : E.u = D.v) (right : E.v = D.u)
    (ptr : E.p ≤ D.p + growth D w) (site : z.pc.size ≤ b)
    (first : Input D s.mem) (xs : JoinEnvelope.Incoming D w)
    (second : Input E z.mem) (ys : JoinEnvelope.Incoming E w) (Z : Program) (K : ℕ) :
    price D P Z s K w + price E P Z z K w ≤
        2 * (D.factor * Unit D.c Z K n (pairWidth n b)) ∧
    growth D w + growth E w ≤ 2 * G n b ∧
    E.p + growth E w ≤ D.p + 2 * G n b := by
  have le := pairWidth_ge n b
  have e : GrowthSizes E w b :=
    ⟨d.rows, d.words, left.symm ▸ d.right, right.symm ▸ d.left⟩
  have next : Sizes E w z.pc P.length (pairWidth n b) :=
    ⟨e.mono le, d.rank.trans le, frontier_bits d.toGrowthSizes d.pointer ptr,
      site.trans le, d.host.trans le⟩
  have cost₁ := price_le (d.mono le) first xs Z K
  have cost₂ := price_le next second ys Z K
  have factor : E.factor = D.factor := by
    unfold Data.factor Data.Q
    rw [left,right,eq]
    omega
  change price E P Z z K w ≤ E.factor * _ at cost₂
  rw [factor,eq] at cost₂
  have space := Nat.add_le_add (growth_le d.toGrowthSizes) (growth_le e)
  rw [two_mul,two_mul]
  exact ⟨Nat.add_le_add cost₁ cost₂,space,by omega⟩

/-- A supported return supplies the pointer premise of the pair estimate. -/
theorem next_of_result {x : Option (Spec.Coeff n)}
    (out : GroupState.Result D s (GroupKernel.finish pc Z) (GroupKernel.funds D Z K w pc) x z)
    (start : E.p ≤ (z.mem 173).toNat) : E.p ≤ D.p + growth D w := by
  obtain ⟨f,word,_,hi,_⟩ := out.1.row
  rw [word, Int.toNat_natCast] at start
  exact start.trans hi

/-- A common warm-list price uses the quota and two caps even when the
first orientation exits at the join or rejects a later debit. -/
def pairFee (c : Schedule) (Z : Program) (K : ℕ) (W : Cost) : Cost := fun n L =>
  2 * warmFee c Z K (fun i j => pairWidth i (W i j)) n L

theorem pairFee_rate {c : Schedule} {ρ δ : ℝ} {W : Cost}
    (fit : Fits c ρ δ) (Z : Program) (K : ℕ) (hw : HasRate W 0) :
    HasRate (pairFee c Z K W) (1 - gamma c) :=
  scale_rate 2 (warmFee_rate fit Z K (pairWidth_rate hw))

theorem pair_warm {W : Cost} (d : Sizes D w s.pc P.length (W n L)) (eq : E.c = D.c)
    (left : E.u = D.v) (right : E.v = D.u)
    (u : D.u ≤ JoinEnvelope.warmSize D.c n L) (v : D.v ≤ JoinEnvelope.warmSize D.c n L)
    (ptr : E.p ≤ D.p + growth D w) (site : z.pc.size ≤ W n L)
    (first : Input D s.mem) (xs : JoinEnvelope.Incoming D w)
    (second : Input E z.mem) (ys : JoinEnvelope.Incoming E w) (Z : Program) (K : ℕ) :
    price D P Z s K w + price E P Z z K w ≤ pairFee D.c Z K W n L ∧
    E.p + growth E w ≤ D.p + 2 * G n (W n L) := by
  obtain ⟨cost,_,space⟩ := pair d eq left right ptr site first xs second ys Z K
  exact ⟨cost.trans (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_right _ (JoinEnvelope.factor_le rfl u v))),space⟩

#print axioms pairWidth
#print axioms pairFee
#print axioms pair
#print axioms next_of_result
#print axioms pairFee_rate
#print axioms pair_warm

end CVPRelease.KernelFee
