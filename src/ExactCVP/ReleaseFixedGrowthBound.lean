import ExactCVP.ReleaseFixedGrowthReader

/-!
# Allocation for one supported pop and the complete list ceiling

The only large multiplier of the per-row cost is the row limit at the
filtered residual rank. The ceiling includes the saved descriptor and
the six words of each descending frame before the allowance for pops.
-/

namespace CVPRelease.FixedGrowth

open CVP.Parameters (Cost HasRate constant_one)
open LinkRate (const_rate rank_rate scale_rate mul_zero_rate)
open LinftySVP.Algorithm (Program State)
open ForestLoop (Batch)
open GramCore (Data Column)
open SpineBudget (Original rowLimit backwards)
open RiseLoop (Input Request base free)
open AuxRequest (job facts)
open AuxSeal (args step last)
open ListSpine (desc variance ceiling)

/-- The growth argument of a single installed slot. -/
def growth (n d L : ℕ) := (rowLimit n d + 1) * U n L

/-- A common digit budget, independent even of the split. -/
def digits : Cost := RisePrice.incrementBits U

theorem digits_rate : HasRate digits 0 := RisePrice.increment_rate U_rate

theorem growth_size (n d L : ℕ) : (growth n d L).size ≤ digits n L :=
  RisePrice.increment_le (G := U) (n := n) (d := d) (L := L) le_rfl

/-- The split may be chosen separately at every rank and length. -/
theorem growth_size_rate (split : Cost) :
    HasRate (fun n L => (growth n (split n L) L).size) 0 :=
  digits_rate.mono fun n L => growth_size n (split n L) L

private theorem assemble {N slots trees R : ℕ} (F cache layer extra tree : ℕ)
    (rows : N ≤ R) (quota : slots ≤ R) (usage : trees ≤ R * (3 * tree)) :
    F + 9 + cache + (N+1)*layer + ((slots+1)*extra + trees) ≤
      F + (R+1)*(9 + cache + layer + extra + 3*tree) := by
  have fixed := Nat.le_mul_of_pos_left (9 + cache) (Nat.succ_pos R)
  have table := Nat.mul_le_mul_right layer (Nat.succ_le_succ rows)
  have finish := Nat.mul_le_mul_right extra (Nat.succ_le_succ quota)
  have batch := usage.trans (Nat.mul_le_mul_right _ (Nat.le_succ R))
  rw [Nat.mul_add (R+1), Nat.mul_add (R+1) _ extra, Nat.mul_add (R+1) _ layer]
  have total := Nat.add_le_add (Nat.add_le_add fixed table) (Nat.add_le_add finish batch)
  simpa only [Nat.add_assoc] using Nat.add_le_add_left total F

variable {m n d a L i unit H g : ℕ} {P : Program} {s v u : State}
  {xs : SpineLaw.Table}

/-- This form works at any reverse-loop input whose certificate is on
its own reversed frame list. The frame save precedes the job frontier. -/
theorem of_request {x : Input m n} {X : Data m n} {y : Column m} {margin : ℚ}
    {hi : i+1 < x.frames.length} (orig : AuxRequest.Original x X y v)
    (cert : Original x.A x.t x.variance margin d a L x.frames.reverse)
    (req : Request x P v unit i hi xs u) (high : 265 ≤ base u.mem) :
    let ok := (facts orig req high).1
    last ok ≤ free u.mem + growth n d L := by
  intro ok
  let j := job x X y i hi xs u
  have rows := (counts cert req X y).1
  obtain ⟨quota, usage⟩ := repeated cert req ok
  have dim : (Batch.fromArgs (args ok)).n ≤ n := rank_le j
  have tail : last ok ≤ (AuxEntry.plan ok).next +
      (((args ok).slots+1)*AuxRate.Extra n + (args ok).reps*step ok) :=
    AuxRate.end_le (u := Batch.fromArgs (args ok)) dim (j.cut_le.trans dim)
      (AuxEntry.plan ok).next (step ok)
  exact (tail.trans (Nat.add_le_add_right (plan_le ok cert.dimension) _)).trans
    (assemble (free u.mem) _ _ _ _ rows quota usage)

variable {D : RootReturn.Data m n}

/-- Align the public projector squares with the actual descent schedule. -/
theorem on_frames (D : RootReturn.Data m n) (H g a : ℕ)
    (cert : Original D.A D.t (variance D) ((D.b : ℚ)/D.q) D.d D.a L
      (backwards D.A (variance D))) :
    let x := desc D H g a
    Original x.A x.t x.variance ((D.b : ℚ)/D.q) D.d D.a L x.frames.reverse := by
  rw [SpineBudget.backwards_eq] at cert
  exact cert

/-- The allocation half of the slot obligation. There is no bound on the
incoming cursor, the host, the tape, the child count or the arrays. -/
theorem allocation (h : ListSpine.Descent D H g a P s v)
    (cert : Original D.A D.t (variance D) ((D.b : ℚ)/D.q) D.d D.a L
      (backwards D.A (variance D)))
    {hi : i+1 < (desc D H g a).frames.length}
    (req : Request (desc D H g a) P v unit i hi xs u) (high : 265 ≤ base u.mem) :
    let ok := (facts h.original req high).1
    last ok ≤ free u.mem + (rowLimit n D.d + 1) * U n L :=
  of_request h.original (on_frames D H g a cert) req high

/-- Total additional space, including all descent records. -/
def span (n d L : ℕ) := 14 + 6*(n+1) + n*growth n d L

theorem ceiling_eq (D : RootReturn.Data m n) (H g a L : ℕ) :
    ceiling D H g a (growth n D.d L) - H =
      14 + 6*(desc D H g a).frames.length + n*growth n D.d L := by
  change H + 14 + 6*(desc D H g a).frames.length + n*growth n D.d L - H = _
  omega

/-- The bound is uniform in the initial address and the two source bases.
It also applies to an input for which no pop is possible. -/
theorem ceiling_sub (D : RootReturn.Data m n) (H g a L : ℕ) :
    ceiling D H g a (growth n D.d L) - H ≤ span n D.d L := by
  rw [ceiling_eq, span]
  exact Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left 6 (desc D H g a).length.2) _) _

/-- The whole increment can also be charged to a single row multiplier. -/
def spanUnit : Cost := fun n L => 14 + 6*(n+1) + n*U n L

theorem spanUnit_rate : HasRate spanUnit 0 :=
  ((const_rate 14).add (scale_rate 6 (rank_rate.add constant_one))).add
    (mul_zero_rate rank_rate U_rate)

theorem span_le (n d L : ℕ) : span n d L ≤ (rowLimit n d + 1)*spanUnit n L := by
  rw [span, growth, spanUnit, Nat.mul_add (rowLimit n d + 1),
    Nat.mul_left_comm n (rowLimit n d + 1)]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _

theorem ceiling_le (D : RootReturn.Data m n) (H g a L : ℕ) :
    ceiling D H g a (growth n D.d L) - H ≤ (rowLimit n D.d + 1)*spanUnit n L :=
  (ceiling_sub D H g a L).trans (span_le ..)

theorem span_size (n d L : ℕ) : (span n d L).size ≤ RisePrice.incrementBits spanUnit n L :=
  RisePrice.increment_le (span_le n d L)

theorem span_size_rate (split : Cost) :
    HasRate (fun n L => (span n (split n L) L).size) 0 :=
  (RisePrice.increment_rate spanUnit_rate).mono fun n L => span_size n (split n L) L

#print axioms growth
#print axioms digits
#print axioms span
#print axioms spanUnit
#print axioms digits_rate
#print axioms growth_size
#print axioms growth_size_rate
#print axioms of_request
#print axioms on_frames
#print axioms allocation
#print axioms ceiling_eq
#print axioms ceiling_sub
#print axioms spanUnit_rate
#print axioms span_le
#print axioms ceiling_le
#print axioms span_size_rate

end CVPRelease.FixedGrowth
