import ExactCVP.ReleaseFlagImage
import ExactCVP.ReleaseBatchChargePrice

/-!
# One uniform clock for the projected batches in the final image

The address growth per step is an analysis bound. It does not need to
be written to memory. All calls use the original, possibly nonmonotone
guest time function at the actual query.
-/
namespace CVPRelease.FlagImage
open LinftySVP.Algorithm (Program addressBits)
open CVP.Parameters
open LinkRate (const_rate rank_rate length_rate mul_zero_rate addressBits_rate scale_rate)
open InputBounds (W clock clock_rate clock_le)
open GramRebase (cacheWidth)

variable {p : Fragments} {c : CVP.Parameters.Schedule} {S : Program} {U extra : Cost}
  {ρ δ : ℝ} {f g x y a b i j n m L l : ℕ}

def start (n L : ℕ) := 260 + 37*L + n*n

def reached (extra : Cost) (n L i : ℕ) := start n L + i*extra n L

def top (extra : Cost) : Cost := fun n L => reached extra n L (n+1)

theorem top_rate (he : HasRate extra 0) : HasRate (top extra) 0 :=
  (((const_rate 260).add (scale_rate 37 length_rate)).add
    (mul_zero_rate rank_rate rank_rate)).add (mul_zero_rate (rank_rate.add constant_one) he)

theorem pick_mono {r r' w w' t t' : ℕ} (hf : f ≤ g) (hp : x ≤ y) (hr : r ≤ r')
    (hm : a ≤ b) (hw : w ≤ w') (hl : l ≤ L) (ht : t ≤ t') (pc len k : ℕ) :
    BatchPick.price f x pc len w a r k l t ≤ BatchPick.price g y pc len w' b r' k L t' := by
  refine Nat.add_le_add (BatchCharge.price_mono hf hp le_rfl le_rfl le_rfl hr hl ht) ?_
  simp only [BatchPick.cap,ScheduleRAM.budget,BatchPick.arena,ScoreRAM.window_price,
    ScoreRAM.tickPrice,ScoreRAM.wordBound,BatchPick.width,ShortestRAM.ticks,
    ShortestRAM.unitsTicks,ScoreRAM.tableTicks,ScoreRAM.coreTicks,ScoreRAM.rowTicks,
    ScoreRAM.dotTicks,ShortestRAM.scanTicks,Nat.pow_eq]
  have := Nat.size_le_size hf
  have := Nat.size_le_size hm
  have := Nat.size_le_size hr
  have := Nat.size_le_size (max_le_max_left (pc+(137+16*len)+90) hf)
  have := Nat.size_le_size (max_le_max_right (pc+(137+16*len)+90) hf)
  gcongr

def pick (p : Fragments) (S : Program) (U extra : Cost) : Cost := fun n L =>
  BatchPick.price (top extra n L) (top extra n L) (batchPC p) S.length
    (cacheWidth L) L n (Driver.rounds n) (W L) (clock U n L)

theorem pick_le (hf : f ≤ top extra n L) (hp : x ≤ f) (hr : i ≤ n) (hm : m ≤ L)
    (hl : l ≤ W L) :
    BatchPick.price f x (batchPC p) S.length (cacheWidth L) m i (Driver.rounds n) l (U i l) ≤
      pick p S U extra n L :=
  pick_mono hf (hp.trans hf) hr hm le_rfl hl (clock_le U hr hl) _ _ _

theorem pick_rate (hr : 0 ≤ ρ) (hu : HasRate U ρ) (he : HasRate extra 0) (p : Fragments)
    (S : Program) : HasRate (pick p S U extra) ρ := by
  have bits := addressBits_rate (top_rate he)
  exact BatchPick.rate hr bits bits (const_rate (addressBits (batchPC p))) GramRebase.cache_rate
    length_rate rank_rate (rank_rate.add (const_rate 3)) InputBounds.W_rate (clock_rate hr hu) _

theorem guard_rate (p : Fragments) (S : Program) :
    HasRate (fun n _ => guardFee p S n) 0 :=
  (const_rate _).add (addressBits_rate rank_rate)

def one (p : Fragments) (S : Program) (U extra pre post : Cost) : Cost := fun n L =>
  pre n L + (pick p S U extra n L + (post n L + guardFee p S n))

def total (p : Fragments) (S : Program) (U extra boot pre post : Cost) : Cost := fun n L =>
  boot n L + guardFee p S n + n*one p S U extra pre post n L

theorem total_rate {boot pre post : Cost}
    (fit : Fits c ρ δ) (hu : HasRate U ρ) (he : HasRate extra 0)
    (hb : HasRate boot 0) (hp : HasRate pre 0) (hq : HasRate post 0)
    (p : Fragments) (S : Program) :
    HasRate (total p S U extra boot pre post) (1-alpha c) := by
  have hr := sub_nonneg.mpr fit.alpha_lt_one.le
  have margin : ρ ≤ 1-alpha c := by
    linarith only [fit.preprocessing,fit.gamma_bounds.1,fit.margins.order.1,fit.margins.order.2]
  have batch := pick_rate hr (hu.raise margin) he p S
  have unit := (hp.raise hr).add (batch.add ((hq.add (guard_rate p S)).raise hr))
  have loop := rank_rate.mul unit
  rw [zero_add] at loop
  exact ((hb.add (guard_rate p S)).raise hr).add loop

#print axioms pick_le
#print axioms total_rate
end CVPRelease.FlagImage
