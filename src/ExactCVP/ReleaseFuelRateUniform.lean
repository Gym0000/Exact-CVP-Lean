import ExactCVP.ReleaseFuelRateSchedule

/-! # Uniform rates for the runs themselves, including variable prefixes -/
namespace CVPRelease.FuelRate

open LinftySVP.Algorithm (Program State run)
open CVP.Parameters (Schedule Cost HasRate Fits alpha)
open Finset (range)
open LinkRate (mul_zero_rate const_rate scale_rate)
open FinishRate (address)

variable {sch : Schedule} {ρ δ : ℝ} {PC Init G N J E : Cost}
  {C : ℕ → ℕ → ℕ → Call} {F K : ℕ → ℕ → ℕ → ℕ}
  {H : ℕ → ℕ → ℕ → Program} {X Z : ℕ → ℕ → ℕ → State}

/-- External cost and external storage growth are different parameters.
A bound on the bit length of G suffices even if G has no finite rate. -/
def budget (sch : Schedule) (PC Init G E : Cost) (n L : ℕ) :=
  schedulePrice sch n L (PC n L) (Init n L) (Moves.bits (G n L)) + E n L

theorem budget_rate (fit : Fits sch ρ δ) (pc : HasRate PC 0) (init : HasRate Init 0)
    (gap : HasRate (fun n L => (G n L).size) 0) (other : HasRate E (1-alpha sch)) :
    HasRate (budget sch PC Init G E) (1-alpha sch) := by
  unfold budget
  simp only [Moves.bits_eq]
  exact (schedule_rates fit pc init gap).2.2.add other

theorem capacity_rates (fit : Fits sch ρ δ) (pc : HasRate PC 0) (init : HasRate Init 0)
    (gap : HasRate (fun n L => (G n L).size) 0) :
    let W := fun n L => scheduleBits sch n L (PC n L) (Init n L) (G n L).size
    HasRate W 0 ∧ HasRate (fun n L => address (W n L)) 0 ∧
    HasRate (fun n L => wordBits (W n L)) 0 ∧
    HasRate (fun n L => 2*wordBits (W n L)+1) 0 ∧
    HasRate (fun n L => scheduleSpace sch n L (PC n L) (Init n L) (G n L).size)
      (directExponent sch) := by
  intro W
  have hw : HasRate W 0 := (schedule_rates fit pc init gap).1
  have words := wordBits_rate hw
  exact ⟨hw,(scale_rate 50 hw).add (const_rate 80),words,
    (scale_rate 2 words).add (const_rate 1),mul_zero_rate (mass_rate fit) (spaceUnit_rate hw)⟩

/-- The three rate bounds are for the same selected prefix. Only the
external additive charge needs a separate time estimate. -/
theorem physical_rates (fit : Fits sch ρ δ) (pc : HasRate PC 0) (init : HasRate Init 0)
    (gap : HasRate (fun n L => (G n L).size) 0)
    (p : ∀ n L, Physical sch n L (PC n L) (Init n L) (G n L) (C n L)
      (F n L) (N n L) (H n L) (X n L) (Z n L) (K n L))
    (le : ∀ n L, J n L ≤ N n L) :
    let fuel := fun n L => ∑ i ∈ range (J n L), K n L i
    let time := fun n L => ∑ i ∈ range (J n L), elapsed (X n L) (Z n L) i
    let price := fun n L => ∑ i ∈ range (J n L), (C n L i).price
    HasRate fuel (directExponent sch) ∧ HasRate time (directExponent sch) ∧
    HasRate price (directExponent sch) ∧
    HasRate (fun n L => (F n L (J n L)).size) 0 ∧
    (∀ other : Cost, HasRate other (1-alpha sch) →
      HasRate (fun n L => fuel n L + other n L) (1-alpha sch) ∧
      HasRate (fun n L => time n L + other n L) (1-alpha sch)) := by
  intro fuel time price
  obtain ⟨width,sharp,_⟩ := schedule_rates fit pc init gap
  have hp : HasRate price (directExponent sch) := sharp.mono fun n L =>
    ((p n L).sums (le n L)).2.2.1.trans ((p n L).sums (le n L)).2.2.2.1
  have ht : HasRate time (directExponent sch) :=
    hp.mono fun n L => ((p n L).sums (le n L)).2.1
  have hk : HasRate fuel (directExponent sch) :=
    ht.mono fun n L => ((p n L).sums (le n L)).1
  exact ⟨hk,ht,hp,width.mono (fun n L => (p n L).budget.cursor (le n L)),
    fun _ other => ⟨(hk.raise (savings fit).2.1).add other,(ht.raise (savings fit).2.1).add other⟩⟩

/-- Simultaneously choose actual machine returns before choosing a
prefix. Empty prefixes allow the family to omit any unused input sizes. -/
theorem uniform (fit : Fits sch ρ δ) (pc : HasRate PC 0) (init : HasRate Init 0)
    (gap : HasRate (fun n L => (G n L).size) 0)
    (bounds : ∀ n L, Run sch n L (PC n L) (Init n L) (G n L) (C n L) (F n L) (N n L))
    (load : ∀ n L, ∀ i < N n L, Loaded (C n L i) (X n L i))
    (here : ∀ n L, ∀ i < N n L,
      Guest.Placed (H n L i) (X n L i).pc (ListFuel.program (X n L i).pc)) :
    ∃ (Z : ℕ → ℕ → ℕ → State) (K : ℕ → ℕ → ℕ → ℕ),
      (∀ n L, Physical sch n L (PC n L) (Init n L) (G n L) (C n L)
        (F n L) (N n L) (H n L) (X n L) (Z n L) (K n L)) ∧
      ∀ J : Cost, (∀ n L, J n L ≤ N n L) →
        HasRate (fun n L => ∑ i ∈ range (J n L), K n L i) (1-alpha sch) ∧
        HasRate (fun n L => ∑ i ∈ range (J n L), elapsed (X n L) (Z n L) i) (1-alpha sch) ∧
        HasRate (fun n L => (F n L (J n L)).size) 0 := by
  choose Z K cert using fun n L => (bounds n L).physical (load n L) (here n L)
  refine ⟨Z,K,cert,fun J hj => ?_⟩
  obtain ⟨fuel,time,_,width,_⟩ := physical_rates fit pc init gap cert hj
  exact ⟨fuel.raise (savings fit).2.1,time.raise (savings fit).2.1,width⟩

/-- Rates for the actual joined clocks and fuel, including intermediate
host work. Links permit a different length for every stochastic gap. -/
theorem linked_rates {Q : ℕ → ℕ → Program} {D : ℕ → ℕ → ℕ → ℕ}
    (fit : Fits sch ρ δ) (pc : HasRate PC 0) (init : HasRate Init 0)
    (gap : HasRate (fun n L => (G n L).size) 0) (other : HasRate E (1-alpha sch))
    (p : ∀ n L, Physical sch n L (PC n L) (Init n L) (G n L) (C n L) (F n L)
      (N n L) (fun _ => Q n L) (X n L) (Z n L) (K n L))
    (links : ∀ n L, Links (Q n L) (X n L) (Z n L) (D n L) (N n L))
    (external : ∀ n L, gapSum (X n L) (Z n L) (N n L) ≤ E n L)
    (le : ∀ n L, J n L ≤ N n L) :
    let fuel := fun n L => ∑ i ∈ range (J n L), (K n L i + D n L i)
    HasRate fuel (1-alpha sch) ∧
    HasRate (fun n L => (X n L (J n L)).time - (X n L 0).time) (1-alpha sch) ∧
    ∀ n L, X n L (J n L) ∈ (run (Q n L) (fuel n L) (X n L 0)).support := by
  intro fuel
  have capped := budget_rate fit pc init gap other
  unfold budget at capped
  simp only [Moves.bits_eq] at capped
  have paid (n L : ℕ) := (p n L).link_bound (links n L) (external n L) (le n L)
  exact ⟨capped.mono (fun n L => (paid n L).1),
    capped.mono (fun n L => Nat.sub_le_iff_le_add'.mpr (paid n L).2.1),
    fun n L => (paid n L).2.2⟩

#print axioms budget
#print axioms budget_rate
#print axioms capacity_rates
#print axioms physical_rates
#print axioms uniform
#print axioms linked_rates

end CVPRelease.FuelRate
