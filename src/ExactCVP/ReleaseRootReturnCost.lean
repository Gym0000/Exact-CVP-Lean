import ExactCVP.ReleaseRootReturnStage

/-! # A binary polynomial for the two adapters together -/
namespace CVPRelease.RootReturn

open LinftySVP.Algorithm (Memory Program State bits addressBits run run_add)
open LinftySVP.Algorithm.Structured (At SameOutside fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open FlagImage (Local Stage)
open Spec (Basis Coeff)
open ScoreRAM (clearedX clearedV)
open CVPBase.Distance (denominator)
open ForestLoop (Batch Ready AtPC cursor)
open CVPRelease.Flow (Exit)

variable {m H k : ℕ} {P : Program} {s z y u : State} {v : Memory}
    {t : Batch} {D : Data m t.n} {xs : List t.Row}

/-- Width and address arguments are in bits. No program-counter,
repetition, reservation or root count is charged in unary. -/
def polynomial (words addr base count cap rank step : ℕ) :=
  2 * charge (words + 2*base + 3*count + 2*cap + rank + step + 2) (addr+5)

theorem widths (D : Data m t.n) (k : ℕ) :
    D.loadWidth t.base t.slots (t.last k) ≤
      D.width + 2*t.base.size + 3*t.count.size + 2*t.cap.size + t.n.size + k.size + 2 := by
  have slots : t.slots.size ≤ t.count.size + t.cap.size := WalkFinish.product_size ..
  have rows := WalkFinish.product_size t.slots t.n
  have start : t.start.size ≤ max t.base.size (t.slots*t.n).size + 1 :=
    WalkFinish.sum_size ..
  have extra := WalkFinish.product_size t.count k
  have top : (t.last k).size ≤ max t.start.size (t.count*k).size + 1 :=
    WalkFinish.sum_size ..
  unfold Data.loadWidth
  omega

theorem uniform (D : Data m t.n) (H k : ℕ) :
    fee H D.width + adapterFee (t:=t) D H k ≤
      polynomial D.width H.size t.base.size t.count.size t.cap.size t.n.size k.size := by
  have addr : addressBits (H+14) ≤ H.size+5 := by
    have a : (H+14).size ≤ max H.size 4 + 1 := WalkFinish.sum_size H 14
    change (H+14).size ≤ _
    omega
  unfold polynomial
  rw [two_mul]
  exact Nat.add_le_add (charge_mono (by omega) addr) (charge_mono (widths D k) addr)

/-- Actual clock differences on any one supported path, with the time
inside the forest excluded. The same polynomial applies to both callers. -/
theorem elapsed (saveRun : Installed D H P s z)
    (endAt : Ready t z.mem k 0 xs y)
    (reloadRun : Prepared D H t.base (cursor y) xs P y u) :
    (z.time-s.time) + (u.time-y.time) ≤
      polynomial D.width H.size t.base.size t.count.size t.cap.size t.n.size k.size := by
  apply Nat.le_trans _ (uniform (t:=t) D H k)
  have first := saveRun.paid.time
  have last := reloadRun.paid.time
  exact Nat.add_le_add (by omega) (Nat.le_trans (by omega) (adapter_bound D H endAt))

#print axioms uniform
#print axioms elapsed

end CVPRelease.RootReturn
