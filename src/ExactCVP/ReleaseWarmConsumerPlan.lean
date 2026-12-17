import ExactCVP.ReleaseWarmConsumerPair

/-!
# Specialization to the history and growth plan of the release image

The uniform numerical statement has no parameter for a pre-header state.
The host program and the paired worker PC are fixed before varying the
input, history, movement list, two grid occurrences and shared tape.
-/

namespace CVPRelease.WarmConsumer

open LinftySVP.Algorithm (Program State)
open CVP.Parameters (Schedule Cost Fits HasRate labels)
open Spec (Basis Coeff cvpBits)
open Greedy (Tapes replay)
open ReleaseImage (Source current hotArgs Plan Valid actual compile slots)
open TapeRAM (Tape)
open TrialStock (atReg)
open TrialTable (coldPairs hotPairs)
open GridRAM (PairAt)

variable {m n J pc width G : ℕ} {A : Basis m n} {t : Fin m → ℚ}
  {x : Tapes n} {us : List (Coeff n)} {w : Tape n} {c : Schedule}
  {u q : Grid.Width} {P S Z : Program} {s z y : State}
  {cap grant listTime U : Cost} {ρ δ : ℝ} {T : ℕ → ℕ} {growth : TrialFold.Fees}
  {plan : Plan}

/-- A single all-history hypothesis on the fixed hot continuation.
The original fields, full movement interval and arena sizes are numerical
restrictions on the parameters, independent of any RAM contents. -/
def Uniform (P S : Program) (U : Cost) (c : Schedule) (pc : ℕ)
    (cap grant listTime : Cost) : Prop :=
  ∀ {m n : ℕ}, Regime.main c n = true → ∀ (A : Basis m n) (t : Fin m → ℚ),
    LinearIndependent ℚ A.col →
    ∀ x ∈ (Greedy.history A (Driver.rounds n) S U n).support,
    ∀ us ∈ (ForestInput.moving (current A x) RecPlan.fair (NetCall.service S U) c 4).support,
    ∀ u ∈ coldPairs (current A x) c, ∀ q ∈ hotPairs (current A x) c,
    ∀ (w : Tape n) (p f : ℕ),
      let L := (cvpBits A t).length
      265 ≤ p → p + (Input.fields (current A x) t).length ≤ f →
      CanonRows.nextFree p m n + us.length*n ≤ f →
      (top f m n (grant n L)).size ≤ cap n L →
      Numerical P c A t x us u q w p f (pc+820) (digits cap n L) (grant n L) (listTime n L)

/-- Read the original wire base from 239. Both the complete wire and
the unreduced movement array precede the outer frame. -/
theorem original (h : Source c A t x us z)
    (e : RoundStack.Start P (RoundStart.core c A t x z Z T width G growth)
      (HotPair.program c Z) pc J growth.trial s) :
    let p := atReg z.mem 239
    265 ≤ p ∧ p + (Input.fields (current A x) t).length ≤ J ∧
      CanonRows.nextFree p m n + us.length*n ≤ J ∧ s.mem 239 = (p : ℤ) ∧
      s.mem 224 = (CanonRows.nextFree p m n : ℤ) ∧ s.mem 105 = (us.length : ℤ) := by
  intro p
  have le : atReg z.mem 212 ≤ J := e.floor
  obtain ⟨high, wire, _, _, rows, _⟩ := h.tower
  rw [h.movement] at rows
  have ptr := (e.fixed 239 (by unfold RoundImage.fixed; decide)).trans
    (h.stock.base_signed 239 (by unfold TrialStock.Base; decide))
  have data := (h.old e).2.1
  rw [Input.fields_length]
  exact ⟨high, wire.trans le, rows.trans le, ptr, data.base, data.count⟩

theorem Uniform.at_start (pay : Uniform P S U c pc cap grant listTime)
    (h : Source c A t x us z)
    (hx : x ∈ (Greedy.history A (Driver.rounds n) S U n).support)
    (hs : us ∈ (ForestInput.moving (current A x) RecPlan.fair (NetCall.service S U) c 4).support)
    (hu : u ∈ coldPairs (current A x) c) (hq : q ∈ hotPairs (current A x) c)
    (e : RoundStack.Start P (RoundStart.core c A t x z Z T width G growth)
      (HotPair.program c Z) pc J growth.trial s)
    (r : HotSetup.Ready true s (atReg z.mem 239) (J+38) (cvpBits (current A x) t).length
      (current A x) t w y)
    (arena : (top (J+38) m n (grant n (cvpBits A t).length)).size ≤ cap n (cvpBits A t).length) :
    let L := (cvpBits A t).length
    Numerical P c A t x us u q w (atReg z.mem 239) (J+38) y.pc
      (digits cap n L) (grant n L) (listTime n L) := by
  intro L
  obtain ⟨high, wire, rows, _⟩ := original h e
  have next : y.pc = s.pc+820 := r.pc
  rw [next, e.here]
  exact pay h.stock.main A t h.stock.full x hx us hs u hu q hq w _ _ high
    (wire.trans (Nat.le_add_right ..)) (rows.trans (Nat.le_add_right ..)) arena

/-- The paired PC in the deployed image, independent of the sampled history. -/
theorem worker_pc (c : Schedule) (S Z : Program) :
    RoundStack.pairedPC (slots c Z) (RoundStart.start S) = 15565 + 32*S.length := by
  rw [RoundStack.paired_eq, RoundStack.directLength]
  change _ + _ + (ListInvoke.direct _).length = _
  rw [ListInvoke.direct_length, (RoundStart.start_eq S).2]
  omega

/-- A sufficient trial allocation through the two LIST returns. The
remaining trial space, if any, is available to the search. -/
def reserve (grant : Cost) : Cost := fun n L =>
  38 + HotSetup.cells L n + 18 + grant n L + 8 + grant n L

/-- The header price uses the binary lengths of the capacity and worker PC. -/
def planBits (plan : Plan) (c : Schedule) (S : Program) : Cost := fun n L =>
  plan.cap c n L + (15565 + 32*S.length).size

theorem planBits_rate (fit : Fits c ρ δ) (valid : Valid plan) (S : Program) :
    HasRate (planBits plan c S) 0 :=
  (valid.cap fit).add (LinkRate.const_rate _)

/-- The capacity of the actual descriptor list controls the whole pair.
This specializes the bit premise when the public plan reserves the two grants. -/
theorem reserved (h : Source c A t x us z)
    (e : RoundStack.Start P (actual plan c A t x z Z T) (HotPair.program c Z) pc J
      (plan.growth n (cvpBits A t).length).trial s)
    (room : reserve grant n (cvpBits A t).length ≤ plan.hotCells n (cvpBits A t).length) :
    let L := (cvpBits A t).length
    let H := top (J+38) m n (grant n L)
    H ≤ J + (plan.growth n L).trial ∧
    H ≤ RoundStart.capacity z.mem (plan.growth n L) ∧ H.size ≤ plan.cap c n L := by
  intro L H
  have rows : m ≤ L := h.stock.inputs.original.rows
  have cells : HotSetup.cells m n ≤ HotSetup.cells L n := by
    unfold HotSetup.cells
    gcongr
  have fit : H ≤ J + (plan.growth n L).trial := by
    rw [show H = _ from top_eq J m n (grant n L)]
    apply Nat.add_le_add_left
    apply le_trans _ room
    change _ ≤ 38 + HotSetup.cells L n + 18 + grant n L + 8 + grant n L
    gcongr
  have inside := fit.trans e.capacity
  exact ⟨fit, inside, (Nat.size_le_size inside).trans (h.limit plan Z T)⟩

#print axioms Uniform
#print axioms original
#print axioms Uniform.at_start
#print axioms worker_pc
#print axioms reserve
#print axioms planBits
#print axioms planBits_rate
#print axioms reserved

end CVPRelease.WarmConsumer
