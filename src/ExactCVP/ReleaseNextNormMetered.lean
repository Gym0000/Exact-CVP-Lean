import ExactCVP.ReleaseNextNormPrices

/-! # One price sum over the search, jump and conditional normalization -/

namespace CVPRelease.NextNorm

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPBase (gsLengthSq)
open GramCore (Data Column)
open GramRebase (cache)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction pivots)
open WindowStep (cut Input Room window allowance)
open WarmTargets (PairAt)
open ExpLoop (Exact)
open FasterSVP.GDD26.Lib.Binary (gcdIterations gcdIterations_le_size)

open GaussRAM (PriceTrace)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (writeTarget)
open WindowStep (inputBits wordBudget addrBudget operandBudget Metered)

variable {m n h a H L : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window} {xs : Fin (n-h) → ℚ} {entry z : State} {P : Program}

variable {mid : State} {j k l b d : ℕ} {q : ℕ → State} {op : ℕ → Instr}

private theorem suffix_trace (tr : PriceTrace P entry z (k+l) q op)
    (first : run P k entry = PMF.pure mid) :
    PriceTrace P mid z l (fun i => q (k+i)) (fun i => op (k+i)) := by
  refine ⟨ExpLoop.same_state ((tr.path k (by omega)).symm.trans first), tr.finish, ?_,
    fun i hi => tr.fetch (k+i) (by omega), fun i hi => tr.next (k+i) (by omega)⟩
  intro i hi
  have run' := tr.path (k+i) (by omega)
  rwa [LinftySVP.Algorithm.run_add, first, PMF.pure_bind] at run'

private theorem early (tr : PriceTrace P entry z (k+l) q op)
    (price : Metered P entry mid k b d) (hj : j < k) :
    FitsPrice b d (q j).mem (op j) ∧
      ∀ r, writeTarget (q j).mem (op j) = some r → bits ((q (j+1)).mem r) ≤ d := by
  obtain ⟨states, ops, short, _, costs⟩ := price
  have same (i : ℕ) (hi : i ≤ k) : q i = states i :=
    ExpLoop.same_state ((tr.path i (by omega)).symm.trans (short.path i hi))
  have hit := tr.fetch j (by omega)
  rw [same j hj.le, short.fetch j hj] at hit
  rw [same j hj.le, same (j+1) hj, ← Option.some.inj hit]
  exact ⟨(costs j hj).1, fun r hr => ((costs j hj).2.2 r hr).2⟩

theorem metered (hh : h ≤ n) (lim : entry.pc+191 ≤ L)
    (br : Branch a h C p xs s P entry mid z L)
    (e : PickScan.Execution (window a h C p) text writes P entry z
      (fuel C h p xs s) (ticks C h p) L) :
    Metered P entry z (fuel C h p xs s) (addrBudget a n L) (wordBudget a n L (inputBits C p)) := by
  let W := window a h C p
  let A := addrBudget a n L
  let B := wordBudget a n L (inputBits C p)
  let k := WindowStep.fuel xs s n
  let l := tailFuel C h p xs s
  have big : max W.hi L < 2^A := Nat.size_le.mp (WindowStep.addr_bound a n h L hh)
  have wd : 2*(W.env 0).width+1 ≤ B :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 (WindowStep.operand_bound hh C p a)) 1
  have len : (lowered guardPair).size ≤ W.hi := by
    rw [guard_size]
    exact le_trans (by decide : 37 ≤ 256) (WindowStep.tight a h C p).layout.room.le
  have width : (W.env (lowered guardPair).size).width = (W.env 0).width := by
    simp [Window.env, max_eq_left len]
  obtain ⟨_, tail, _⟩ := guard_exact (WindowStep.tight ..) br.original.output
  have data := PickScan.local_prefix (by rfl) tail br.original.execution.live br.here
  rw [width, guard_size] at data
  have bit : bits (mid.mem 55) ≤ 2*(W.env 0).width+1 := by
    rw [br.original.output.result.stop]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_pos _
  obtain ⟨states, ops, tr, sum⟩ := e.cost
  change PriceTrace P entry z (k+l) states ops at tr
  have suffix := suffix_trace tr br.original.execution.span.run
  have site : mid.pc+37 ≤ L := by rw [br.site]; exact lim
  refine ⟨states, ops, tr, sum, fun j hj => ?_⟩
  change j < k+l at hj
  have bound : FitsPrice A B (states j).mem (ops j) ∧
      ∀ r, writeTarget (states j).mem (ops j) = some r → bits ((states (j+1)).mem r) ≤ B := by
    by_cases first : j < k
    · exact early tr br.original.prices first
    have pos : j = k+(j-k) := by omega
    rw [pos]
    have result := tail_prices data br.here suffix bit site big wd (show j-k < l by omega)
    exact result
  have on := (e.inside hj (tr.support hj.le)).1
  exact ⟨bound.1, cost_le_price bound.1, fun r hr =>
    ⟨e.stores j hj _ (tr.support hj.le) on _ (tr.fetch j hj) r hr, bound.2 r hr⟩⟩

/-- Enlarge an operand bound without changing the trace or its prices. -/
theorem metered_mono (h : Metered P entry z k b d) (le : d ≤ H) :
    Metered P entry z k b H := by
  obtain ⟨states, ops, tr, sum, costs⟩ := h
  refine ⟨states, ops, tr, sum, fun j hj => ?_⟩
  obtain ⟨fit, _, hit⟩ := costs j hj
  have big : FitsPrice b H (states j).mem (ops j) :=
    ⟨fit.1, fun x hx => (fit.2 x hx).trans le⟩
  exact ⟨big, cost_le_price big, fun r hr => ⟨(hit r hr).1, (hit r hr).2.trans le⟩⟩

#print axioms metered
#print axioms metered_mono

end CVPRelease.NextNorm
