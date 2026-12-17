import ExactCVP.ReleaseOrientForkClosed

/-! # A complete Compose.Runs certificate on the dense side

This specialization uses the seven-instruction double-timeout body.
Even its two descriptor flags may initially be dirty. Every write in
every placement stays in the low bank or at F or F+2.
-/

namespace CVPRelease.OrientFork

open LinftySVP.Algorithm (Memory Program State run bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment SameOutside Op testState testState_pc transfer
  transfer_pc transfer_mem)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule hot)
open Spec (Basis Coeff)
open Edge (Fits RowAt TableAt ExactRun rowView)

variable {m n : ℕ}

open CVPRelease.Flow (Exit Segment)
open FlagImage (Stage)
variable {r : Request m n} {k L pc : ℕ} {body : Text} {P Z : Program} {T : ℕ → ℕ}
  {s z y : State}

variable {cap : Caps} {ν : PMF (Exit (Replies n))} {μ : PMF (Exit (Coeff n))}

namespace Timeout

def window (r : Request m n) : Window :=
  ⟨258, max r.ceiling (r.F+4+n), (r.window 0).width + (r.foldWindow 0 (r.F+4)).width, by decide⟩

theorem exact {u : Memory} (a : Raw r u) (large : r.cutoff < r.count)
    (tail : Guest.Clean (r.F+4) u) :
    ∃ v, ExactRun (window r) (program slot) u v (5*(n-hot r.c n)+65) (cells r.F) ∧
      Folded r (reply r) v := by
  have base := a.layout.high
  have room : Room r (window r) := by
    have small := a.layout.room 0
    have le : (r.window 0).hi ≤ (window r).hi := le_max_left ..
    have width : (r.window 0).width ≤ (window r).width := Nat.le_add_right ..
    exact ⟨small.base.trans le, ⟨small.test.bank.trans_le le, small.test.width.trans width⟩,
      small.h.trans width⟩
  obtain ⟨z, frontPath, d⟩ := front_exact a room
  have off : ¬ 0 < z 210 := mt d.on.mp (not_le.mpr large)
  obtain ⟨x, body, done⟩ := slot_exact d.raw (clean_low frontPath.frame (by omega) tail)
  have areaLe : (area r.F).hi ≤ (window r).hi :=
    (Nat.le_add_right _ n).trans (le_max_right ..)
  have runBody : ExactRun (window r) slot z x 7 (cells r.F) :=
    ⟨BudgetGate.widenSteps areaLe (Nat.zero_le _) body.steps, body.frame, body.writes⟩
  have input := d.raw.keep (frame base body.frame)
  obtain ⟨y, fold, res⟩ := finish_exact input done
  have runFold : ExactRun (window r) finish x y 34 low :=
    ⟨BudgetGate.widenSteps (le_max_right ..) (Nat.le_add_left ..) fold.steps, fold.frame, fold.writes⟩
  have sub : low ⊆ cells r.F := Finset.subset_union_left
  have code := runBody.seq (runFold.enlarge sub)
  have branch := Build.Trace.ifNonpos (r := r[210]) (a := sparse) off room.test.bank
    (d.word _) (sub (mem_low.mpr (.inr rfl))) (show Build.Trace (window r) (cells r.F) (denseArm slot)
      z y (7+34) from ⟨code.steps, code.frame, code.writes⟩)
  have arithmetic : 5*(n-hot r.c n)+65 = r.frontTicks+(1+(7+34)+2) := by
    rw [Request.frontTicks, OrientTest.exactTicks, OrientTest.exponent,
      ite_eq_right (show ¬ r.u*r.v ≤ OrientTest.threshold r.c n from not_le.mpr large)]
    omega
  rw [arithmetic]
  exact ⟨_, (frontPath.enlarge sub).seq ⟨branch.steps, branch.frame, branch.writes⟩,
    res.control ((SameOutside.refl {256} y).update (by decide) 1)⟩

theorem program_runs {u : Memory} (a : Raw r u) (big : Meter.limit r.c n < r.u+r.v)
    (large : r.cutoff < r.count) (tail : Guest.Clean (r.F+4) u) :
    let ticks := 5*(n-hot r.c n)+65
    Runs (window r) (program slot) u ticks (cells r.F) (fun v =>
      Raw r v ∧ SameOutside (cells r.F) u v ∧ Resident r.F (0 : Coeff n) v ∧
      v 217 = ((r.F+4 : ℕ) : ℤ) ∧ v 225 = ((r.F+4+n : ℕ) : ℤ) ∧
      ∀ Z T, Orient.law r.c r.B r.t r.w r.xs r.ys Z T = PMF.pure (read n v)) ∧
    PrefixIn (program slot) u ticks (cells r.F) := by
  obtain ⟨v, path, res⟩ := exact a large tail
  have law (Z : Program) (T : ℕ → ℕ) : r.law Z T = PMF.pure (read n v) := by
    rw [Request.dense_law (not_le.mpr large), orders big, PMF.pure_map, res.result.read_eq]
    rfl
  exact ⟨path.runs ⟨res.raw, path.frame, res.result, res.ptr, res.tail, law⟩, path.writes⟩

#print axioms exact
#print axioms program_runs

end Timeout

end CVPRelease.OrientFork

