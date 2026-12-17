import ExactCVP.ReleaseOrientRatePair

/-! # A numerical upper bound for the complete linked price -/
namespace CVPRelease.OrientRate

open CVP.Parameters (Schedule hot)
open LinftySVP.Algorithm (Program)
open OrientFork (Request Packet polynomial)
open OrientLink (data width limit slot bound)
open OrderPair (cap)
open OrientSwitch (densePC exitPC)

variable {m n s pc len w b a : ℕ} {r : Request m n} {P Z : Program}

/-- One common polynomial for a sparse step and the initial test. -/
def scan (w : ℕ) :=
  (1 + 3*(8*w + 2*w + 4) + Nat.pow (11*(8*w) + 3*w + 32) 2) *
    (5*w+41+64*(w+1)*(w+1))

/-- Includes both optional replies, the fallback row and the return transfer. -/
def close (w : ℕ) :=
  (1 + 3*w + Nat.pow (11*w + 4*(w+2) + w + 6) 2) * (34*((w+1)*(w+1)) + 38)

/-- The branch sum allows either comparison outcome at the same rank.
Only the sparse term carries the product cutoff. -/
def bill (c : Schedule) (Z : Program) (K n s w : ℕ) :=
  (Nat.pow 2 (n-hot c n)+1)*scan w + (scan w + (pair c Z K n s w + close w))

theorem polynomial_le {k : ℕ} (hm : m ≤ w) (hn : n ≤ w) (hk : k ≤ 8*w) :
    polynomial m n k ≤ scan w := by
  rw [polynomial,scan,Nat.pow_eq]
  gcongr

namespace Widths
variable (d : Widths r Z pc len s w)
include d

theorem test_le : r.frontCost r.inputBits (exitPC (slot Z) pc) ≤ scan w := by
  have h := (OrientFork.uniform_poly d.sparse).trans
    (polynomial_le d.rows d.rank le_rfl)
  exact le_trans (Nat.mul_le_mul_left _ (by omega)) h

theorem scan_le :
    polynomial m n (r.widths r.inputBits (exitPC (slot Z) pc)) ≤ scan w :=
  polynomial_le d.rows d.rank d.sparse

theorem fold_le :
    r.foldCost (width r+2) (cap (data r) (width r)) (exitPC (slot Z) pc) ≤ close w := by
  have addr : (max (cap (data r) (width r)+n) (exitPC (slot Z) pc)).size ≤ w := by
    rcases le_total (cap (data r) (width r)+n) (exitPC (slot Z) pc) with h|h
    · rw [max_eq_right h]; exact d.label
    · rw [max_eq_left h]; exact d.addr (le_max_right ..)
  have := d.words
  have := d.wire
  have := d.rows
  have := d.rank
  rw [Request.foldCost,close,Nat.pow_eq]
  gcongr

theorem packet_le {p : Packet n} (top : p.top ≤ cap (data r) (width r)) :
    (r.foldWindow (width r+2) p.top).unit (exitPC (slot Z) pc) * (p.ticks m+2) ≤ close w :=
  (OrientFork.fold_charge r _ _ top).trans d.fold_le

end Widths

theorem Widths.price_le (d : Widths r Z pc P.length s w) (K : ℕ) :
    OrientLink.price r P Z K pc ≤ bill r.c Z K n s w := by
  rw [OrientLink.price,OrientSwitch.charge,bill]
  split
  · exact (Nat.mul_le_mul_left _ d.scan_le).trans (Nat.le_add_right ..)
  · exact (Nat.add_le_add d.test_le (Nat.add_le_add (d.pair_le K) d.fold_le)).trans
      (Nat.le_add_left ..)

/-- Pointwise theorem for arbitrary inputs and arbitrary placements.
No fit, execution, solver or geometric premise is needed. -/
theorem bounds (Z : Program) (K : ℕ) (h : Sizes r pc P.length b s a) :
    OrientLink.limit r ≤ r.F + room n b s ∧
    OrientLink.price r P Z K pc ≤ bill r.c Z K n s (clockWidth r.c Z n b s a) :=
  ⟨h.toInputs.space,(h.widths Z).price_le K⟩

#print axioms scan
#print axioms close
#print axioms bill
#print axioms polynomial_le
#print axioms Widths.test_le
#print axioms Widths.scan_le
#print axioms Widths.fold_le
#print axioms Widths.packet_le
#print axioms Widths.price_le
#print axioms bounds
end CVPRelease.OrientRate
