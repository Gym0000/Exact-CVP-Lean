import ExactCVP.ReleaseRoundStartTable

/-! # Uniform bounds at the original CVP length -/
namespace CVPRelease.RoundStart

open LinftySVP.Algorithm (Memory State Program run WellFormed bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff cvpBits)
open CVP.Parameters (Schedule Cost Fits HasRate)
open Greedy (Tapes replay)

open ColdCache (width dataBound finish)
open LinkRate (rank_rate length_rate const_rate mul_zero_rate scale_rate)
open FlagImage (Local)
variable {m n p q f : ℕ} {B A : Basis m n} {t : Fin m → ℚ} {s a b z : State}
    {P : Program} {c : Schedule} {x : Tapes n} {us : List (Coeff n)}
variable {ρ δ : ℝ} {L : ℕ}

def scoreWidth : Cost := fun _ L => InputBounds.W L + L

def pointers (c : Schedule) : Cost := fun n L =>
  ColdCache.pointerBound L n (TrialTable.pointers c n L)

/-- Charge all 239 cache instructions using the updated table frontier.
The two final blocks have straight-line prices independent of placement. -/
def price (c : Schedule) (pc : ℕ) : Cost := fun n L =>
  ColdCache.cost L n (dataBound c n L) (TrialTable.pointers c n L) pc.size +
    (TurnStack.cost 258 0 3 + (28 + (L+n+TrialTable.pointers c n L+12)^2)*5)

def spacePrice (c : Schedule) (pc : ℕ) : Cost := fun n L => 2 * price c pc n L

theorem score_rate : HasRate scoreWidth 0 := InputBounds.W_rate.add length_rate

theorem pointers_rate (fit : Fits c ρ δ) : HasRate (pointers c) 0 :=
  (((TrialTable.pointers_rate fit).add (scale_rate 2 length_rate)).add
    (scale_rate 4 rank_rate)).add (const_rate 10)

theorem rate (fit : Fits c ρ δ) (pc : ℕ) : HasRate (price c pc) 0 := by
  have data := ColdCache.data_rate fit
  have k := const_rate
  have r := rank_rate.add (k 1)
  have addr := ((pointers_rate fit).add (k pc.size)).add (k 9)
  have gram := ((data.add (mul_zero_rate r r)).add
    (mul_zero_rate r (length_rate.add (scale_rate 2 data)))).add (k 1)
  have words := (((scale_rate 3 gram).add addr).add (k 2)).add (k 1)
  have first := mul_zero_rate (((k 1).add (scale_rate 3 addr)).add
    (SvcRate.pow_rate words 2)) ColdCache.tick_rate
  have copy := ((length_rate.add rank_rate).add (TrialTable.pointers_rate fit)).add (k 12)
  exact first.add ((k (TurnStack.cost 258 0 3)).add
    (mul_zero_rate ((k 28).add (SvcRate.pow_rate copy 2)) (k 5)))

theorem space_rate (fit : Fits c ρ δ) (pc : ℕ) : HasRate (spacePrice c pc) 0 :=
  scale_rate 2 (rate fit pc)

theorem pointer_le (rows : m ≤ L) (size : f.size ≤ TrialTable.pointers c n L) :
    (finish f m n).size ≤ pointers c n L := by
  apply (ColdCache.finish_bits ..).trans
  unfold pointers ColdCache.pointerBound
  gcongr

namespace Stages
variable (e : Stages P s a b z p q f B t)
include e

theorem paid (rows : m ≤ L) (wide : width B t s.mem ≤ dataBound c n L)
    (ptr : f.size ≤ TrialTable.pointers c n L) :
    Local P s z (price c s.pc n L) := by
  have first := e.cache.local_run (ColdCache.cost_mono rows wide ptr le_rfl)
  have cost : z.time ≤ b.time + (28 + (L+n+TrialTable.pointers c n L+12)^2)*5 := by
    apply e.copy.paid.trans
    unfold copyWidth
    gcongr
  have last : Local P b z ((28 + (L+n+TrialTable.pointers c n L+12)^2)*5) :=
    ⟨⟨5,Nat.le_mul_of_pos_left 5 (by omega),e.copy.run_eq⟩,cost,e.copy.live⟩
  exact first.join (e.root.localRun.join last)

/-- An upper bound for both peak and current RAM space at every tick.
The baseline includes any stale words present on entry. -/
theorem safe {T : ℕ} (paid : z.time ≤ s.time + T) :
    TapeRAM.PrefixSafe P s (ticks m n) T (writes f m n) := by
  intro j hj v hv
  obtain ⟨live,fr⟩ := e.charged.caller _ hj _ hv
  obtain ⟨u,hu,later⟩ := LinftySVP.Algorithm.run_support_extend P s v hj hv
  rw [e.deterministic,PMF.mem_support_pure_iff] at hu
  subst u
  have time := (FasterSVP.RAM.run_time_mono _ _ _ _ later).trans paid
  have growth := TapeRAM.run_growth hv
  have peak : TapeRAM.baseline v ≤ TapeRAM.baseline s + 2*T := by omega
  exact ⟨live,fr,time,(le_max_left ..).trans peak,(le_max_right ..).trans peak⟩

theorem certificate :
    let E := writes f m n
    let W := ColdCache.window f m n (width B t s.mem)
    let k := ticks m n
    Runs W text s.mem k E (fun v => v = z.mem ∧ Output p q f B t s.mem v) ∧
    Steps W text s.mem z.mem k ∧ PrefixIn text s.mem k E ∧ SameOutside E s.mem z.mem ∧
    run P k s = PMF.pure z ∧ z.pc = s.pc+247 ∧ z.halted = false ∧
    DenomRAM.Billed P s z k ∧ ∀ fuel, run P (k+fuel) s = run P fuel z :=
  ⟨e.exactPath.runs ⟨rfl,e.output⟩,e.exactPath.steps,e.exactPath.writes,e.exactPath.frame,
    e.deterministic,e.charged.next,e.copy.live,e.billed,e.resume⟩

end Stages

#print axioms price
#print axioms pointers
#print axioms spacePrice
#print axioms scoreWidth
#print axioms rate
#print axioms pointers_rate
#print axioms space_rate
#print axioms Stages.paid
#print axioms Stages.safe
#print axioms Stages.certificate
end CVPRelease.RoundStart
