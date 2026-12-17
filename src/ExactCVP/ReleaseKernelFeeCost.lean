import ExactCVP.ReleaseKernelFeeVisit

/-! # A factored bound for the caller's entire orientation charge -/

namespace CVPRelease.KernelFee

open CVP.Parameters (Schedule)
open LinftySVP.Algorithm (Program State)
open GroupGate (Data Input)
open GroupKernel (finish funds price)

variable {m n w b pc len K : ℕ} {D : Data m n} {Z P : Program} {s : State}

/-- One factor pays for two group steps per unit of quota, a separate
tile allowance per unit, and the terminal pair of branches. -/
def reserve (Z : Program) (K n A : ℕ) :=
  2 * cycle Z K n A + rectangle Z K n A + (jump A + jump A)

/-- Explicit charge per unit of quota, left length, right length or fixed
overhead. The join pays once for fuel and once for the machine charge. -/
def Unit (c : Schedule) (Z : Program) (K n b : ℕ) :=
  let A := width c Z n b
  2 * JoinEnvelope.unitCost (7*b) + entry A + reserve Z K n A

theorem unitCost_mono {a b : ℕ} (le : a ≤ b) :
    JoinEnvelope.unitCost a ≤ JoinEnvelope.unitCost b := by
  simp only [JoinEnvelope.unitCost, JoinEnvelope.steps, JoinEnvelope.binary,
    JoinEnvelope.reserve, GroupBuild.rate, Nat.pow_eq]
  gcongr

theorem join_width_le (d : Sizes D w pc len b) :
    m+n+D.p.size+D.u.size+D.v.size+len.size+w ≤ 7*b := by
  have := d.rows
  have := d.rank
  have := d.pointer
  have := d.left
  have := d.right
  have := d.host
  have := d.words
  omega

theorem reserve_le {A : ℕ} (h : Widths D Z w pc A) (K : ℕ) :
    GroupEngine.reserve D (funds D Z K w pc) ≤ D.factor * reserve Z K n A := by
  obtain ⟨group, tile, stop⟩ := funds_le h K
  have q : D.Q ≤ D.factor := by unfold Data.factor; omega
  have pos : 0 < D.factor := Nat.succ_pos _
  rw [reserve, Nat.mul_add D.factor, Nat.mul_add D.factor, ← Nat.mul_assoc D.factor 2,
    Nat.mul_comm D.factor 2]
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 q) group) (Nat.mul_le_mul q tile))
    (stop.trans (Nat.le_mul_of_pos_left _ pos))

private theorem collect {f x y a b u v : ℕ} (pos : 0 < f)
    (hx : x ≤ y) (ha : a ≤ b) (hu : u ≤ f * v) :
    2*f*x + a + u ≤ f * (2*y + b + v) := by
  rw [Nat.mul_add f, Nat.mul_add f, ← Nat.mul_assoc f 2, Nat.mul_comm f 2]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hx)
    (ha.trans (Nat.le_mul_of_pos_left _ pos))) hu

/-- The precise sum used by a caller. This is a scalar estimate on the
original data. It needs neither a machine entry nor a successful draw. -/
theorem sum_le (d : Sizes D w pc len b) (Z : Program) (K : ℕ) :
    2*(D.Q+D.u+D.v+1) *
        JoinEnvelope.unitCost (m+n+D.p.size+D.u.size+D.v.size+len.size+w) +
      GroupEntry.overhead D pc (finish pc Z) +
      GroupEngine.reserve D (funds D Z K w pc) ≤
    (D.Q+D.u+D.v+1) * Unit D.c Z K n b := by
  have h := widths d Z
  exact collect (Nat.succ_pos _) (unitCost_mono (join_width_le d)) (entry_le h) (reserve_le h K)

/-- The starting width controls all six original regions. No bound is
needed on inactive registers or output data. -/
theorem price_le_sum (h : Input D s.mem) (words : JoinEnvelope.Incoming D w)
    (P Z : Program) (K : ℕ) :
    price D P Z s K w ≤
      2*(D.Q+D.u+D.v+1) *
          JoinEnvelope.unitCost (m+n+D.p.size+D.u.size+D.v.size+P.length.size+w) +
        GroupEntry.overhead D s.pc (finish s.pc Z) +
        GroupEngine.reserve D (funds D Z K w s.pc) := by
  have d : JoinEnvelope.Sizes D P.length
      (m+n+D.p.size+D.u.size+D.v.size+P.length.size+w) :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega,
      JoinEnvelope.incoming_mono words (Nat.le_add_left ..)⟩
  obtain ⟨charge, fuel, _⟩ := JoinEnvelope.bounds h d
  unfold price GroupEngine.price GroupEntry.pre
  rw [two_mul, Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add fuel charge) le_rfl) le_rfl

theorem price_le (d : Sizes D w s.pc P.length b) (h : Input D s.mem)
    (words : JoinEnvelope.Incoming D w) (Z : Program) (K : ℕ) :
    price D P Z s K w ≤ (D.Q+D.u+D.v+1) * Unit D.c Z K n b :=
  (price_le_sum h words P Z K).trans (sum_le d Z K)

/-- Equivalent entry interface using the actual maximum in old memory. -/
theorem price_le_of_memory (d : Sizes D w s.pc P.length b) (h : Input D s.mem)
    (words : D.width s.mem ≤ w) (Z : Program) (K : ℕ) :
    price D P Z s K w ≤ D.factor * Unit D.c Z K n b :=
  price_le d h ((JoinEnvelope.width_iff h).mp words) Z K

#print axioms reserve
#print axioms Unit
#print axioms reserve_le
#print axioms sum_le
#print axioms price_le_sum
#print axioms price_le
#print axioms price_le_of_memory

end CVPRelease.KernelFee
