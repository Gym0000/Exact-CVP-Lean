import ExactCVP.ReleaseTrialAggregateStage

/-!
# Single materialization of the descriptor table

The table has one fallback plus one record per direct or repeated hot
visit. Its charge includes the actual relocation address. The returned
word 212 supplies the starting width for the moving-cursor estimate.
-/
namespace CVPRelease.TrialAggregate

open CVP.Parameters (Schedule Cost Fits HasRate alpha beta cold hot)
open LinkRate (const_rate scale_rate mul_zero_rate)
open DenomRAM (addrLen)
open FilterPrice (pointers pointers_rate)
open Spec (Basis)

def countCap (c : Schedule) : Cost := fun n L =>
  InputBounds.W L + 1 + InputBounds.W L * copies c n

/-- Executable form of the filter pointer bound. Use the same binary
length and powers as the public wire formulas. -/
def pointerBits (c : Schedule) : Cost := fun n L =>
  let wire := 8 * Nat.pow (MovePrice.parameter n L + 1) 2
  let cells := InputBounds.W L + n + n*n + L + (2 + 2*(L*n)) + 2 + wire + 2*(wire*wire)
  let draws := InputBounds.W L * Nat.pow 2 (132 * hot c n)
  let grown := MoveLimits.addr n L + addrLen (draws * cells) + 1
  grown + MoveLimits.digits n L + L + 2*n + 5 + 4*FilterWidths.count n L + 66

theorem pointerBits_eq (c : Schedule) (n L : ℕ) :
    pointerBits c n L = pointers c n L := by
  unfold pointerBits
  dsimp only
  rw [addr_eq]
  rfl

def tableBits (c : Schedule) : Cost := fun n L =>
  let b := pointerBits c n L
  let w := addrLen (InputBounds.W L)
  b + w + b + w + addrLen (copies c n) + b

def initial (c : Schedule) : Cost := fun n L =>
  max (pointerBits c n L) (addrLen (3 * countCap c n L)) + 1

def tablePrice (c : Schedule) (pc : ℕ) : Cost := fun n L =>
  TurnTable.timeBudget (countCap c n L) (tableBits c n L) (addrLen pc)

def combined (c : Schedule) (q : Policy) (pc : ℕ) : Cost := fun n L =>
  tablePrice c pc n L + price c q (initial c) n L

variable {c : Schedule} {ρ δ : ℝ} {m n L X Y f : ℕ} {A : Basis m n}

theorem countCap_rate (fit : Fits c ρ δ) : HasRate (countCap c) (beta c) := by
  have h := InputBounds.W_rate.mul (copies_rate fit)
  rw [zero_add] at h
  exact ((InputBounds.W_rate.add (const_rate 1)).raise
    (fit.margins.saving.trans fit.margins.order.1).le).add h

theorem addr_rate {R : Cost} (h : HasRate R ρ) :
    HasRate (fun n L => addrLen (R n L)) 0 := by
  simp only [addr_eq]
  exact FinishRate.size_rate h

theorem tableBits_rate (fit : Fits c ρ δ) : HasRate (tableBits c) 0 := by
  have p : HasRate (pointerBits c) 0 :=
    (pointers_rate fit).mono fun n L => (pointerBits_eq c n L).le
  have w := addr_rate InputBounds.W_rate
  exact ((((p.add w).add p).add w).add (addr_rate (copies_rate fit))).add p

theorem initial_rate (fit : Fits c ρ δ) : HasRate (initial c) 0 :=
  (FinishRate.max_rate (show HasRate (pointerBits c) 0 from
    (pointers_rate fit).mono fun n L => (pointerBits_eq c n L).le) (addr_rate (scale_rate 3 (countCap_rate fit)))).add
    (const_rate 1)

theorem tablePrice_rate (fit : Fits c ρ δ) (pc : ℕ) :
    HasRate (tablePrice c pc) (beta c) := by
  have d := ((tableBits_rate fit).add (const_rate (addrLen pc))).add (const_rate 10)
  have e := d.add (const_rate 3)
  have unit := ((const_rate 1).add (scale_rate 3 d)).add (mul_zero_rate e e)
  have count := (countCap_rate fit).add
    ((const_rate 1).raise (fit.margins.saving.trans fit.margins.order.1).le)
  have h := unit.mul (scale_rate 20 count)
  rw [zero_add] at h
  exact h

theorem combined_rate {q : Policy} (fit : Fits c ρ δ) (v : Valid c q) (pc : ℕ) :
    HasRate (combined c q pc) (1 - alpha c) :=
  ((tablePrice_rate fit pc).raise (by
    linarith only [fit.margins.trials, fit.gamma_bounds.2])).add
    (v.price_rate fit (initial_rate fit))

theorem count_le (g : InputBounds.GridBounds A L) (c : Schedule) :
    TurnTable.count (lowCount A c) (highCount A c) (copies c n) ≤ countCap c n L :=
  Nat.add_le_add (Nat.add_le_add_right (g.filtered _) _)
    (Nat.mul_le_mul_right _ (g.pairs _ _))

theorem tableBits_le (g : InputBounds.GridBounds A L) (left : X ≤ f) (right : Y ≤ f)
    (start : f.size ≤ pointers c n L) :
    TurnTable.inputBits X (lowCount A c) Y (highCount A c) (copies c n) f ≤ tableBits c n L := by
  simp only [TurnTable.inputBits, tableBits, pointerBits_eq, addr_eq]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add ((Nat.size_le_size left).trans start)
      (Nat.size_le_size (g.filtered _))) ((Nat.size_le_size right).trans start))
    (Nat.size_le_size (g.filtered _))) _) start

theorem initial_le (g : InputBounds.GridBounds A L) (start : f.size ≤ pointers c n L) :
    (f + 3 * TurnTable.count (lowCount A c) (highCount A c) (copies c n)).size ≤
      initial c n L := by
  rw [initial, pointerBits_eq, addr_eq]
  exact (TurnTable.sum_size ..).trans (Nat.add_le_add_right (max_le_max start
    (Nat.size_le_size (Nat.mul_le_mul_left 3 (count_le g c)))) _)

theorem tablePrice_le (g : InputBounds.GridBounds A L) (left : X ≤ f) (right : Y ≤ f)
    (start : f.size ≤ pointers c n L) (pc : ℕ) :
    TurnTable.timeBudget (TurnTable.count (lowCount A c) (highCount A c) (copies c n))
      (TurnTable.inputBits X (lowCount A c) Y (highCount A c) (copies c n) f) pc.size ≤
        tablePrice c pc n L := by
  have count := count_le g c
  have bits := tableBits_le g left right start
  rw [tablePrice, addr_eq]
  unfold TurnTable.timeBudget
  dsimp only
  gcongr

theorem ticks_le (g : InputBounds.GridBounds A L) (c : Schedule) (pc : ℕ) :
    TurnTable.ticks (lowCount A c) (highCount A c) (copies c n) ≤ tablePrice c pc n L := by
  refine (TurnTable.ticks_le ..).trans ?_
  exact (Nat.mul_le_mul_left 20 (Nat.add_le_add_right (count_le g c) 1)).trans
    (Nat.le_mul_of_pos_left _ (by omega))

#print axioms countCap
#print axioms pointerBits
#print axioms tableBits
#print axioms initial
#print axioms tablePrice
#print axioms combined
#print axioms initial_rate
#print axioms pointerBits_eq
#print axioms countCap_rate
#print axioms addr_rate
#print axioms tableBits_rate
#print axioms tableBits_le
#print axioms count_le
#print axioms ticks_le
#print axioms tablePrice_rate
#print axioms combined_rate
#print axioms initial_le
#print axioms tablePrice_le

end CVPRelease.TrialAggregate
