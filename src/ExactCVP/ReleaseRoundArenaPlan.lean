import ExactCVP.ReleaseRoundRun
import ExactCVP.ReleaseTrialAggregate
import ExactCVP.ReleaseOrientRate
import ExactCVP.ReleaseSpineBudget
import ExactCVP.ReleaseHotSetup
import ExactCVP.ReleaseColdCache
import ExactCVP.ReleaseLinkRate
import ExactCVP.ReleaseJoinEnvelope

/-!
# Additive reservations for the chronological trial controller

All numerical allowances are fixed before the first descriptor is read.
Only the binary lengths of the two list increments enter the rate proofs.
The cost of a placed program is never used to choose an address.
-/
namespace CVPRelease.RoundArena

open CVP.Parameters (Schedule Cost HasRate Fits)
open LinkRate (length_rate rank_rate const_rate scale_rate mul_zero_rate addressBits_rate)

/-- A list increment is measured from the free address *after* its caller's push.
The same hot increment is available independently on each of the two calls. -/
structure Plan where
  cold : Cost
  hot : Cost
  B : Cost

def Small (f : Cost) : Prop := HasRate (fun n L => (f n L).size) 0

structure Rates (p : Plan) : Prop where
  cold : Small p.cold
  hot : Small p.hot
  data : HasRate p.B 0

variable {p : Plan} {c : Schedule} {ρ δ : ℝ} {m n L F : ℕ}

/-- The cached setup has two gaps before the shift and two denominator
words. There is one shared residual area and there are two charts. -/
def setup (n m : ℕ) :=
  2*n + 4*m + 9*(m*n+m) + 4 + 2*(n*n+3*n+1)

theorem cursor_eq (F m n : ℕ) :
    HotSetup.cursor true F m n = F + setup n m := by
  change HotSetup.finish F m n = _
  rw [HotSetup.finish_eq]
  unfold setup
  omega

theorem setup_exact (F m n : ℕ) :
    HotSetup.cursor true F m n - F = setup n m := by
  rw [cursor_eq, Nat.add_sub_cancel_left]

theorem setup_le (hm : m ≤ L) : setup n m ≤ setup n L := by
  unfold setup
  gcongr

/-- The orientation frame does not protect 257. Up to four additional
cells may be used to save the link and other caller words. -/
def guard : ℕ := 4

def Plan.direct (p : Plan) : Cost := fun n L => 38 + p.cold n L

def Plan.paired (p : Plan) (c : Schedule) : Cost := fun n L =>
  38 + setup n L + 18 + p.hot n L + 8 + p.hot n L + guard + OrientRate.G c p.B n L

def Plan.tariff (p : Plan) (c : Schedule) : TrialAggregate.Tariff :=
  ⟨p.direct, p.paired c, fun n _ => n, fun _ _ => 0⟩

/-- Allocation fees only. The scorer and the close do not move the frontier. -/
def Plan.fees (p : Plan) (c : Schedule) (n L : ℕ) : TrialFold.Fees :=
  (p.tariff c).fees n L

theorem fees_eq (p : Plan) (c : Schedule) (n L : ℕ) :
    p.fees c n L = ⟨38 + p.cold n L,
      38 + setup n L + 18 + p.hot n L + 8 + p.hot n L + 4 + OrientRate.G c p.B n L,
      n, 0⟩ := rfl

/-- A bound on additional cells for the whole script, excluding the
descriptor table and the cold cache already present on entry. -/
def Plan.growth (p : Plan) (c : Schedule) : Cost := TrialAggregate.envelope c (p.tariff c)

/-- Start from the post-table bound. Apply the cold cache allocation once. -/
def floorBits (c : Schedule) : Cost := fun n L =>
  ColdCache.pointerBound L n (5 * TrialAggregate.pointerBits c n L + n + 9 + 8)

/-- A single public width for the endpoint, all inner cursors and all
descriptor indices. It can be chosen before pricing either branch. -/
def Plan.width (p : Plan) (c : Schedule) : Cost := fun n L =>
  floorBits c n L + DenomRAM.addrLen (p.growth c n L) + 1

theorem floorBits_eq (c : Schedule) (n L : ℕ) :
    floorBits c n L = ColdCache.pointerBound L n (TrialTable.pointers c n L) := by
  rw [floorBits, TrialAggregate.pointerBits_eq]
  rfl

theorem setup_rate : HasRate setup 0 := by
  have rect := (mul_zero_rate length_rate rank_rate).add length_rate
  have chart := ((mul_zero_rate rank_rate rank_rate).add (scale_rate 3 rank_rate)).add
    (const_rate 1)
  exact ((((scale_rate 2 rank_rate).add (scale_rate 4 length_rate)).add
    (scale_rate 9 rect)).add (const_rate 4)).add (scale_rate 2 chart)

theorem floorBits_rate (fit : Fits c ρ δ) : HasRate (floorBits c) 0 := by
  simp only [show floorBits c = fun n L => ColdCache.pointerBound L n
    (TrialTable.pointers c n L) from funext fun n => funext fun L => floorBits_eq c n L]
  exact (((TrialTable.pointers_rate fit).add (scale_rate 2 length_rate)).add
    (scale_rate 4 rank_rate)).add (const_rate 10)

theorem Small.add {f g : Cost} (hf : Small f) (hg : Small g) :
    Small (fun n L => f n L + g n L) :=
  OrientRate.size_add_rate (X := f) (Y := g) hf hg

theorem Small.mul {f g : Cost} (hf : Small f) (hg : Small g) :
    Small (fun n L => f n L * g n L) :=
  OrientRate.size_mul_rate (X := f) (Y := g) hf hg

theorem small_of_rate {f : Cost} {e : ℝ} (h : HasRate f e) : Small f := addressBits_rate h

theorem small_const (k : ℕ) : Small (fun _ _ => k) := const_rate k.size

theorem Rates.direct (h : Rates p) : Small p.direct :=
  (small_const 38).add h.cold

theorem Rates.paired (h : Rates p) (fit : Fits c ρ δ) : Small (p.paired c) := by
  have start := ((small_const 38).add (small_of_rate setup_rate)).add (small_const 18)
  have both := (((start.add h.hot).add (small_const 8)).add h.hot).add (small_const guard)
  have orient : Small (OrientRate.G c p.B) := OrientRate.G_size_rate fit h.data
  exact both.add orient

theorem Rates.growth (h : Rates p) (fit : Fits c ρ δ) : Small (p.growth c) := by
  have w := small_of_rate InputBounds.W_rate
  have copies := small_of_rate (TrialAggregate.copies_rate fit)
  have pair := w.mul (copies.mul (h.paired fit))
  exact ((w.mul h.direct).add ((small_of_rate rank_rate).add pair)).add (small_const 0)

theorem Rates.width (h : Rates p) (fit : Fits c ρ δ) : HasRate (p.width c) 0 := by
  have sz : HasRate (fun n L => (p.growth c n L).size) 0 := h.growth fit
  apply (((floorBits_rate fit).add sz).add (const_rate 1)).mono
  intro n L
  rw [Plan.width, TrialAggregate.addr_eq]

theorem floor_bound (hm : m ≤ L) (ptr : F.size ≤ TrialTable.pointers c n L) :
    (ColdCache.finish F m n).size ≤ floorBits c n L := by
  apply (ColdCache.finish_bits ..).trans
  rw [floorBits_eq]
  unfold ColdCache.pointerBound
  gcongr

theorem endpoint_bound {k : ℕ} (floor : F.size ≤ floorBits c n L)
    (bill : k ≤ p.growth c n L) : (F+k).size ≤ p.width c n L := by
  have := Nat.size_le_size bill
  apply (WalkFinish.sum_size ..).trans
  rw [Plan.width, TrialAggregate.addr_eq]
  omega

#print axioms setup
#print axioms guard
#print axioms Plan.direct
#print axioms Plan.paired
#print axioms Plan.tariff
#print axioms Plan.fees
#print axioms Plan.growth
#print axioms floorBits
#print axioms Plan.width
#print axioms setup_exact
#print axioms Rates.width
#print axioms endpoint_bound

end CVPRelease.RoundArena
