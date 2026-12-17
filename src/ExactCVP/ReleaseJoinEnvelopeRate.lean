import ExactCVP.ReleaseJoinEnvelopePhysical

/-!
# Original size indices and the single-call exponent

The common bound may be formed from independent rate-zero functions. For
fixed schedules the two numerical list bounds can themselves be exponential.
Their binary lengths enter the unit and their values enter only the factor.
-/

namespace CVPRelease.JoinEnvelope

open CVP.Parameters (Schedule Cost HasRate Fits gamma hot table expTwo expTwo_le
  expTwo_sub expTwo_add constant_one)
open LinftySVP.Algorithm (Program State)
open LinftySVP.Algorithm.Structured (At)
open GroupGate (Data Input jointProgram)
open LinkRate (const_rate mul_zero_rate scale_rate addressBits_rate rank_rate)

variable {m n N L w b : ℕ} {D : Data m n} {s : State} {P : Program}

theorem incoming_mono (h : Incoming D w) (le : w ≤ b) : Incoming D b :=
  ⟨⟨fun i j => (h.rows i j).trans le, fun j => (h.shift j).trans le,
    fun i j => (h.matrix i j).trans le, fun i => (h.first i).trans le⟩,
    fun i j => (h.other i j).trans le, fun j => (h.second j).trans le⟩

/-- Independent budgets, all in bits except the two dimensions.
The host length also bounds the placed entry and return counters. -/
def combine (M R F X Y A H G : Cost) (len : ℕ) : Cost := fun N L =>
  M N L + R N L + F N L + X N L + Y N L + A N L + H N L + G N L + ShortBits.width len

variable {M R F X Y A H G : Cost}

theorem combine_rate (hm : HasRate M 0) (hr : HasRate R 0) (hf : HasRate F 0)
    (hx : HasRate X 0) (hy : HasRate Y 0) (ha : HasRate A 0) (hh : HasRate H 0)
    (hg : HasRate G 0) (len : ℕ) : HasRate (combine M R F X Y A H G len) 0 :=
  (((((((hm.add hr).add hf).add hx).add hy).add ha).add hh).add hg).add (const_rate (ShortBits.width len))

theorem combined_sizes (hm : m ≤ M N L) (hr : n ≤ R N L) (hf : D.p.size ≤ F N L)
    (hx : D.u.size ≤ X N L) (hy : D.v.size ≤ Y N L)
    (xs : ∀ x ∈ D.xs, Twice.Fits (A N L) x) (ys : ∀ y ∈ D.ys, Twice.Fits (A N L) y)
    (shift : Twice.Fits (H N L) D.shift) (cleared : D.C.Bounded (G N L)) (len : ℕ) :
    Sizes D len (combine M R F X Y A H G len N L) := by
  unfold combine
  rw [ShortBits.width_eq]
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  apply incoming_of_entries
  · intro x h j; exact (xs x h j).trans (by omega)
  · intro y h j; exact (ys y h j).trans (by omega)
  · intro j; exact (shift j).trans (by omega)
  · intro i j; exact (cleared.matrix i j).trans (by omega)
  · intro i; exact (cleared.first i).trans (by omega)
  · intro i; exact (cleared.second i).trans (by omega)

/-- Uniform over all entries, histories, placements and schedules at the
same original indices. No upper bound on either numerical list length. -/
theorem uniform_inputs (hm : HasRate M 0) (hr : HasRate R 0) (hf : HasRate F 0)
    (hx : HasRate X 0) (hy : HasRate Y 0) (ha : HasRate A 0) (hh : HasRate H 0)
    (hg : HasRate G 0) (P : Program) :
    let B := combine M R F X Y A H G P.length
    HasRate (Unit B) 0 ∧
    ∀ N L m n (D : Data m n) (s : State), Input D s.mem → s.halted = false →
      At P s.pc (jointProgram s.pc) → m ≤ M N L → n ≤ R N L → D.p.size ≤ F N L →
      D.u.size ≤ X N L → D.v.size ≤ Y N L →
      (∀ x ∈ D.xs, Twice.Fits (A N L) x) → (∀ y ∈ D.ys, Twice.Fits (A N L) y) →
      Twice.Fits (H N L) D.shift → D.C.Bounded (G N L) →
      (s.pc+770).size ≤ P.length.size ∧
      Contract D P s ((Meter.limit D.c n + D.u + D.v + 1) * Unit B N L) := by
  intro B
  refine ⟨Unit_rate (combine_rate hm hr hf hx hy ha hh hg _),?_⟩
  intro N L m n D s input live place rows rank ptr left right xs ys shift cleared
  exact ⟨(placement place).2.2,
    physical input (combined_sizes rows rank ptr left right xs ys shift cleared _) live place⟩

variable {c : Schedule} {ρ δ r : ℝ} {S : Cost}

theorem limit_rate (fit : Fits c ρ δ) :
    HasRate (fun n _ => Meter.limit c n) (1 - gamma c) := by
  have base : HasRate (fun n _ => 2^(n-hot c n)) (1 - gamma c) := by
    refine ⟨0, fun η hη => ⟨2, by decide, fun n _ => ?_⟩⟩
    rw [pow_zero, mul_one, Nat.cast_pow, Nat.cast_ofNat,
      ← expTwo_sub (fit.integer n).hot_le]
    have e := expTwo_le (show (n : ℝ) - hot c n ≤ 1 + (1 - gamma c + η)*n by
      linarith only [(fit.floor_hot n).2, mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) n)])
    rwa [expTwo_add, show expTwo 1 = 2 by simp [expTwo]] at e
  exact scale_rate 512 base

/-- The cap used by both calls to the warm list program, on the full support. -/
def warmSize (c : Schedule) : Cost := fun n _ => Nat.pow 2 (table n + 18*hot c n)

theorem warmSize_eq (c : Schedule) (n L : ℕ) :
    warmSize c n L = Lists.budget (table n) (hot c n) := rfl

theorem warmSize_le (fit : Fits c ρ δ) (n L : ℕ) :
    warmSize c n L ≤ Meter.limit c n := by
  have h := (fit.integer n).list
  have small : table n + 18*hot c n ≤ n - hot c n := by omega
  exact (Nat.pow_le_pow_right (n := 2) (by decide) small).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 512))

theorem warmSize_rate (fit : Fits c ρ δ) : HasRate (warmSize c) (1 - gamma c) :=
  (limit_rate fit).mono (warmSize_le fit)

/-- M bounds the row dimension, F the pointer width, A the signed widths,
and S the numerical lengths. The original rank is n. -/
def scale (M F A S : Cost) (len : ℕ) : Cost := fun n L =>
  M n L + n + F n L + A n L + ShortBits.width (S n L) + ShortBits.width len

def factor (c : Schedule) (S : Cost) : Cost := fun n L =>
  Meter.limit c n + S n L + S n L + 1

def fee (c : Schedule) (M F A S : Cost) (len : ℕ) : Cost := fun n L =>
  factor c S n L * Unit (scale M F A S len) n L

def room (c : Schedule) (M S : Cost) : Cost := fun n L =>
  factor c S n L * reserve (M n L) n

theorem scale_rate_zero (hm : HasRate M 0) (hf : HasRate F 0) (ha : HasRate A 0)
    (hs : HasRate S r) (len : ℕ) : HasRate (scale M F A S len) 0 := by
  unfold scale
  simp only [ShortBits.width_eq]
  exact ((((hm.add rank_rate).add hf).add ha).add (addressBits_rate hs)).add (const_rate len.size)

theorem factor_rate (fit : Fits c ρ δ) (hs : HasRate S r) (le : r ≤ 1 - gamma c) :
    HasRate (factor c S) (1 - gamma c) := by
  have nonneg : 0 ≤ 1 - gamma c := by linarith only [fit.gamma_bounds.2]
  exact (((limit_rate fit).add (hs.raise le)).add (hs.raise le)).add (constant_one.raise nonneg)

theorem fee_rate (fit : Fits c ρ δ) (hm : HasRate M 0) (hf : HasRate F 0)
    (ha : HasRate A 0) (hs : HasRate S r) (le : r ≤ 1 - gamma c) (len : ℕ) :
    HasRate (fee c M F A S len) (1 - gamma c) :=
  mul_zero_rate (factor_rate fit hs le) (Unit_rate (scale_rate_zero hm hf ha hs len))

theorem room_rate (fit : Fits c ρ δ) (hm : HasRate M 0)
    (hs : HasRate S r) (le : r ≤ 1 - gamma c) :
    HasRate (room c M S) (1 - gamma c) :=
  mul_zero_rate (factor_rate fit hs le)
    (((scale_rate 2 rank_rate).add (scale_rate 2 hm)).add (const_rate 9))

theorem factor_le (eq : D.c = c) (left : D.u ≤ S n L) (right : D.v ≤ S n L) :
    D.factor ≤ factor c S n L := by
  unfold Data.factor Data.Q factor
  rw [eq]
  omega

/-- The allocation increment is independent of the incoming pointer and its width. -/
theorem room_le (eq : D.c = c) (pos : 0 < D.u) (rows : m ≤ M n L)
    (left : D.u ≤ S n L) (right : D.v ≤ S n L) (a : D.Draw) :
    D.next a ≤ D.p + room c M S n L := by
  refine (next_le pos a).trans (Nat.add_le_add_left
    (Nat.mul_le_mul (factor_le eq left right) ?_) _)
  unfold reserve
  omega

theorem cost_le {len : ℕ} (eq : D.c = c) (h : Input D s.mem) (rows : m ≤ M n L)
    (ptr : D.p.size ≤ F n L) (data : Incoming D (A n L))
    (left : D.u ≤ S n L) (right : D.v ≤ S n L) :
    Estimate D s.mem len (fee c M F A S len n L) := by
  have d : Sizes D len (scale M F A S len n L) := by
    have u := Nat.size_le_size left
    have v := Nat.size_le_size right
    simp only [scale,ShortBits.width_eq]
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,incoming_mono data (by omega)⟩
  exact (estimate h d).mono (Nat.mul_le_mul_right _ (factor_le eq left right))

/-- A ready-to-use fixed-host theorem. Arbitrary numerical caps of the
stated rate are allowed, including ones strictly larger than the meter. -/
theorem fixed (fit : Fits c ρ δ) (hm : HasRate M 0) (hf : HasRate F 0)
    (ha : HasRate A 0) (hs : HasRate S r) (le : r ≤ 1 - gamma c) (P : Program) :
    HasRate (fee c M F A S P.length) (1 - gamma c) ∧
    HasRate (room c M S) (1 - gamma c) ∧
    ∀ n L m (D : Data m n) (s : State), D.c = c → Input D s.mem → s.halted = false →
      At P s.pc (jointProgram s.pc) → m ≤ M n L → D.p.size ≤ F n L →
      Incoming D (A n L) → D.u ≤ S n L → D.v ≤ S n L →
      Contract D P s (fee c M F A S P.length n L) ∧
      ∀ a, D.next a ≤ D.p + room c M S n L := by
  refine ⟨fee_rate fit hm hf ha hs le _,room_rate fit hm hs le,?_⟩
  intro n L m D s eq h live place rows ptr data left right
  exact ⟨execute h live place (cost_le eq h rows ptr data left right),
    room_le eq h.layout.pos rows left right⟩

end CVPRelease.JoinEnvelope
