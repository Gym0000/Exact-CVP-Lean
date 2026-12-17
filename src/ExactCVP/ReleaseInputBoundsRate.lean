import ExactCVP.ReleaseInputBoundsHistory
import ExactCVP.ReleaseInputBoundsMovement

/-!
# Nonmonotone guest clocks at reduced ranks

The two finite maxima are cost bounds only. Calls observe the guest at
the original clock evaluated on the actual rank and actual wire length.
The prices below charge just the decoded service intervals.
-/

namespace CVPRelease.InputBounds

open Spec (Basis svpBits)
open CVP.Parameters (Cost HasRate expTwo expTwo_le)
open LinftySVP.Algorithm (Program)
open SvcRate (SmallBits)
open LinkRate (rank_rate const_rate mul_zero_rate)

variable {m n r l L : ℕ} {A B : Basis m n} {x : Greedy.Tapes n}
  {S : Program} {U F P I : Cost} {ρ : ℝ}

/-- Inclusive maximum, including its rank-zero or length-zero argument. -/
def maxThrough (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | i+1 => Nat.max (maxThrough f i) (f (i+1))

theorem le_maxThrough (f : ℕ → ℕ) (h : r ≤ n) : f r ≤ maxThrough f n := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero h, maxThrough]
  | succ n ih =>
    rw [maxThrough]
    rcases Nat.eq_or_lt_of_le h with e | lt
    · rw [e]
      exact Nat.le_max_right ..
    · exact (ih (Nat.le_of_lt_succ lt)).trans (Nat.le_max_left ..)

theorem maxThrough_at (f : ℕ → ℕ) (n : ℕ) : ∃ i ≤ n, maxThrough f n = f i := by
  induction n with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ n ih =>
    rw [maxThrough]
    rcases le_total (maxThrough f n) (f (n+1)) with h | h
    · exact ⟨_, le_rfl, max_eq_right h⟩
    · obtain ⟨i, hi, eq⟩ := ih
      exact ⟨i, Nat.le_succ_of_le hi, (max_eq_left h).trans eq⟩

def rankMax (U : Cost) : Cost := fun n l => maxThrough (fun r => U r l) n

/-- A maximum over the entire rectangle of possible request parameters. -/
def clock (U : Cost) : Cost := fun n L => maxThrough (rankMax U n) (W L)

theorem clock_le (U : Cost) (hr : r ≤ n) (hl : l ≤ W L) : U r l ≤ clock U n L :=
  (le_maxThrough (fun i => U i l) hr).trans (le_maxThrough (rankMax U n) hl)

theorem rankMax_rate (hr : 0 ≤ ρ) (hu : HasRate U ρ) : HasRate (rankMax U) ρ := by
  obtain ⟨k, hk⟩ := hu
  refine ⟨k, fun η hη => ?_⟩
  obtain ⟨C, pos, bound⟩ := hk η hη
  refine ⟨C, pos, fun n l => ?_⟩
  obtain ⟨r, le, eq⟩ := maxThrough_at (fun i => U i l) n
  rw [rankMax, eq]
  have h : expTwo ((ρ + η) * r) ≤ expTwo ((ρ + η) * n) :=
    expTwo_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (add_nonneg hr hη.le))
  exact (bound r l).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg C)) (by positivity))

/-- Reindex only after taking the two maxima. No endpoint evaluation of
the supplied clock is used to dominate a smaller argument. -/
theorem clock_rate (hr : 0 ≤ ρ) (hu : HasRate U ρ) : HasRate (clock U) ρ := by
  have cap := SvcRate.queryCap_rate (rankMax_rate hr hu) W_rate
  refine cap.mono fun n L => ?_
  obtain ⟨l, hl, eq⟩ := maxThrough_at (rankMax U n) (W L)
  rw [clock, eq]
  apply SvcRate.le_queryCap
  exact hl.trans ((Nat.le_succ _).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by decide))))

open ShortBits (width)

/-- Evaluate the existing decoder charge with binary widths computed by
logarithms. The journal includes the length cell and all the input bits. -/
def decodedPrice (f p pc size l t : ℕ) : ℕ :=
  let cap := ShortBits.cap l
  let slots := l + 1 + (t + 1)
  let stop := Simulation.boundary (pc + 17) size
  let journal := ((List.range (l + 1)).map fun i => width (Guest.data f i) + 1).foldr Nat.add 0
  let setup := (17 + width p + width l) + (25 + (width l + 1) * (width l + 1))
  let install := 308 * (l + 1) * (1 + width f + width (pc + 2))
  let invoke := journal + 64*t + (t+1) * (4096 * (1 + width f + width stop + width slots))
  let exportCost := 224 * ((1 + min cap slots) * (1 + width f + width stop) + t + 1) +
    201 * ((slots+1) * (1 + width f + width slots + width (stop+20)))
  let gate := 275 * ((1+cap) * (1 + width f + width (Tags.gatePC pc size))) + 6*t
  let parse := (1 + 3 * width f + Nat.pow (cap + 5 * width f + 6) 2 + 7) * Decode.fuel cap
  setup + install + (201 * invoke + exportCost) + gate + parse

theorem decodedPrice_eq (f p pc size l t : ℕ) :
    decodedPrice f p pc size l t = Decode.price f p pc size l t := by
  simp only [decodedPrice, Decode.price, Tags.price, Tags.allowance, VectorCall.price,
    VectorCall.setupPrice, Export.linkedBudget, Export.overhead, Invoke.allowance,
    Simulation.price, Guest.logBits, List.length_range, ShortBits.width_eq, List.sum_eq_foldr]
  rfl

/-- Envelopes for the three placement arguments are indexed by the
original dimensions of the cost problem, even for smaller-rank calls. -/
def price (S : Program) (U F P I : Cost) : Cost :=
  fun n L => decodedPrice (F n L) (P n L) (I n L) S.length (W L) (clock U n L)

theorem price_rate (hr : 0 ≤ ρ) (hu : HasRate U ρ) (hf : SmallBits F) (hp : SmallBits P)
    (hi : SmallBits I) (S : Program) : HasRate (price S U F P I) ρ := by
  unfold price
  simp only [decodedPrice_eq]
  exact SvcRate.price_rate_of_bits hr hf hp hi W_rate (clock_rate hr hu) S.length

theorem price_le (S : Program) (U : Cost) (hr : r ≤ n) (hl : l ≤ W L)
    {f p i : ℕ} (hf : f ≤ F n L) (hp : p ≤ P n L) (hi : i ≤ I n L) :
    Decode.price f p i S.length l (U r l) ≤ price S U F P I n L := by
  rw [price, decodedPrice_eq]
  exact SvcRate.price_mono hf hp hi le_rfl hl (clock_le U hr hl)

/-- A selected query can depend arbitrarily on the history. -/
theorem selected_rate {rank length : Cost} (hr : 0 ≤ ρ) (hu : HasRate U ρ)
    (rank_le : ∀ n L, rank n L ≤ n) (length_le : ∀ n L, length n L ≤ W L) :
    HasRate (fun n L => U (rank n L) (length n L)) ρ :=
  (clock_rate hr hu).mono fun n L => clock_le U (rank_le n L) (length_le n L)

theorem History.call (h : History B S U x L) (i : Fin n) :
    let l := (svpBits (Greedy.query B x i)).length
    U (n-i.val) l ≤ clock U n L ∧
      ∀ {f p pc : ℕ}, f ≤ F n L → p ≤ P n L → pc ≤ I n L →
        Decode.price f p pc S.length l (U (n-i.val) l) ≤ price S U F P I n L :=
  ⟨clock_le U (Nat.sub_le ..) (h.steps i).request.length,
    fun hf hp hi => price_le S U (Nat.sub_le ..) (h.steps i).request.length hf hp hi⟩

def greedyPrice (S : Program) (U F P I : Cost) : Cost :=
  fun n L => n * Driver.rounds n * price S U F P I n L

theorem greedyPrice_rate (hr : 0 ≤ ρ) (hu : HasRate U ρ) (hf : SmallBits F)
    (hp : SmallBits P) (hi : SmallBits I) (S : Program) :
    HasRate (greedyPrice S U F P I) ρ := by
  have cnt := mul_zero_rate rank_rate (rank_rate.add (const_rate 3))
  have total := cnt.mul (price_rate hr hu hf hp hi S)
  rw [zero_add] at total
  exact total

/-- Sum the real decoder prices for every batch and repetition. Addresses
may change even between two calls to the same projected basis. -/
theorem History.total_price (h : History B S U x L)
    (f p pc : (i : Fin n) → Fin (x i).length → ℕ)
    (hf : ∀ i j, f i j ≤ F n L) (hp : ∀ i j, p i j ≤ P n L) (hi : ∀ i j, pc i j ≤ I n L) :
    (∑ i : Fin n, ∑ j : Fin (x i).length,
      let l := (svpBits (Greedy.query B x i)).length
      Decode.price (f i j) (p i j) (pc i j) S.length l (U (n-i.val) l)) ≤
        greedyPrice S U F P I n L := by
  calc
    _ ≤ ∑ i : Fin n, ∑ _j : Fin (x i).length, price S U F P I n L :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (h.call i).2 (hf i j) (hp i j) (hi i j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        ← Finset.sum_mul, h.count, greedyPrice]

/-- A skipped plan costs zero at the service boundary. -/
theorem Movement.plan_price (h : Movement A L) (S : Program) (U : Cost)
    (tape : NetTape.Tape n (Moves.height A (Moves.gridExponent A)))
    {f p pc : ℕ} (hf : f ≤ F n L) (hp : p ≤ P n L) (hi : pc ≤ I n L) :
    SvcRate.planPrice S U f p pc (NetTape.prepare A (Moves.height A (Moves.gridExponent A)) tape)
      ≤ price S U F P I n L := by
  cases req : NetTape.prepare A (Moves.height A (Moves.gridExponent A)) tape with
  | padding | rejected => exact Nat.zero_le _
  | ask q => exact price_le S U le_rfl (h.issued req).2.1 hf hp hi

#print axioms decodedPrice
#print axioms decodedPrice_eq
#print axioms maxThrough
#print axioms le_maxThrough
#print axioms maxThrough_at
#print axioms rankMax
#print axioms rankMax_rate
#print axioms clock
#print axioms clock_le
#print axioms price
#print axioms price_le
#print axioms greedyPrice
#print axioms clock_rate
#print axioms selected_rate
#print axioms price_rate
#print axioms greedyPrice_rate
#print axioms History.call
#print axioms History.total_price
#print axioms Movement.plan_price

end CVPRelease.InputBounds
