import ExactCVP.ReleaseRoundStartCore

/-! # Using the existing round contracts with the moving table frontier -/
namespace CVPRelease.RoundStart

open LinftySVP.Algorithm (Memory State Program run WellFormed bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis Coeff cvpBits)
open CVP.Parameters (Schedule Cost Fits HasRate)
open Greedy (Tapes replay)

open RoundImage (Core Branches Calls Start fees End costAll)
open FlagImage (Stage)
open LargeGate (Main)
open CVP.Parameters (alpha)
variable {m n p q f : ℕ} {B A : Basis m n} {t : Fin m → ℚ} {s a b z : State}
    {P : Program} {c : Schedule} {x : Tapes n} {us : List (Coeff n)}
variable {Z : Program} {T : ℕ → ℕ} {pc D H : ℕ} {r : Core m n} {br : Branches}

/-- The exact public round handoff with a live source. Price the fold
using the script read by the initial tail. No clause about an obsolete
value of register 212 is needed by the existing implementation. -/
theorem handoff (h : Start r pc z) (source : r.source = z.mem)
    (site : Guest.Placed P pc (RoundImage.program br pc)) (calls : Calls P r br pc D H) :
    ∃ μ, Stage P z (costAll r br pc D H) (RoundImage.law r)
      (SearchFork.reached (pc+(RoundImage.program br pc).length)
        r.inputLength r.top.size r.change) μ := by
  obtain ⟨_,tail⟩ := h.tail
  have read : TurnTable.read r.source = r.script := by rw [source]; exact tail.table.read_eq
  have loc := RoundImage.sites site
  obtain ⟨y,mv,entry⟩ := RoundImage.boot h loc
  rw [← read] at entry
  have impl := RoundImage.implementation h.base loc calls
  obtain ⟨μ,path⟩ := PaidFold.Plan.execute _ impl _ _ _ entry
  rw [TrialFold.reference] at path
  have price : (TrialFold.plan P r.B r.t r.source r.source r.search (fees r br pc D H)
      (RoundImage.Ready r pc) (End r br pc)).price (TurnTable.read r.source) =
      TrialFold.bill (fees r br pc D H) r.refs.xs.length r.refs.ys.length r.refs.N := by
    rw [read]
    exact TrialFold.prices _ r.refs.X _ r.refs.Y _ _
  rw [price] at path
  rw [← RoundImage.done_eq]
  exact FlagImage.Stage.before path mv

/-- Default numerical capacity for any proposed fees. It depends only on
the current first free address and sums over the actual descriptor list. -/
def capacity (u : Memory) (growth : TrialFold.Fees) :=
  (u 212).toNat + ((TurnTable.read u).map (TrialFold.fee growth)).sum

theorem Ready.capacity_eq (h : Ready c A t x us z) (growth : TrialFold.Fees) :
    let B := (replay A x n).basis
    capacity z.mem growth + growth.done = (z.mem 212).toNat +
      TrialFold.bill growth (TrialTable.coldPairs B c).length
        (TrialTable.hotPairs B c).length (TrialTable.copies c n) := by
  dsimp only
  rw [capacity,Nat.add_assoc,h.resident.read_eq,script,TrialFold.prices]

theorem Ready.start_at_capacity (h : Ready c A t x us z) (full : LinearIndependent ℚ A.col)
    (Z : Program) (T : ℕ → ℕ) (growth : TrialFold.Fees) (fallback : n ≤ growth.fallback) :
    Start (core c A t x z Z T (baseWidth n (cvpBits A t).length)
      (capacity z.mem growth) growth) z.pc z :=
  h.start full le_rfl fallback le_rfl Z T

/-- Dynamic local contracts for the two calls. The prologue, allocation,
initial memory, interpretation, and change-of-basis table are conclusions
of the preceding stages and impose no new consumer obligations. -/
def Supplies (P : Program) (br : Branches) (c : Schedule) (A : Basis m n)
    (t : Fin m → ℚ) (x : Tapes n) (z : State) (Z : Program) (T : ℕ → ℕ) (bill cap : ℕ) : Prop :=
  ∃ w G growth D H,
    let r := core c A t x z Z T w G growth
    baseWidth n (cvpBits A t).length ≤ w ∧ n ≤ growth.fallback ∧ capacity z.mem growth ≤ G ∧
    G.size ≤ cap ∧ costAll r br z.pc D H ≤ bill ∧ Calls P r br z.pc D H

theorem consume {bill cap : ℕ} (h : Ready c A t x us z) (full : LinearIndependent ℚ A.col)
    (site : Guest.Placed P z.pc (RoundImage.program br z.pc))
    (supplied : Supplies P br c A t x z Z T bill cap) :
    ∃ μ, Stage P z bill (TrialTable.walk (replay A x n).basis t z.mem c Z T)
      (SearchFork.reached (z.pc+(RoundImage.program br z.pc).length)
        (cvpBits A t).length cap (replay A x n).change) μ := by
  obtain ⟨w,G,growth,D,H,wide,fallback,room,bound,cost,calls⟩ := supplied
  obtain ⟨μ,stage⟩ := handoff (h.start full wide fallback room Z T) rfl site calls
  have paid := TrialAggregate.widen stage cost
  refine ⟨μ,paid.segment,paid.law,?_⟩
  intro y hy
  obtain ⟨⟨pc,live,well,u,i,j,lo,hi,l,r,bits,data⟩,time⟩ := paid.post y hy
  exact ⟨⟨pc,live,well,u,i,j,lo,hi,l,r,bits.trans bound,data⟩,time⟩

abbrev Family := Schedule → Program → Program → Branches

def body (family : Family) : Main :=
  fun c S Z => RoundImage.program (family c S Z)

/-- Optional specialization of the continuation. Only calls and numerical
budgets are supplied by the client, with no further RAM start hypothesis. -/
def CallsPending (family : Family) : Prop :=
  ∀ {c : Schedule} {S Z : Program} {ρ δ : ℝ},
    Fits c ρ δ → ∀ hs : Spec.ExactSVP S ρ, Spec.Triangle Z δ →
    ∀ T K, 0 < (K:ℕ) → (∀ P : ℕ, 2 ≤ P → ((T P:ℕ):ℝ) ≤ K * (P:ℝ)^((3:ℝ)-δ)) →
    Signed.Calls Z T →
    ∃ hi F : Cost, HasRate hi (1-alpha c) ∧ HasRate F 0 ∧
    ∀ m n, Regime.main c n = true → ∀ A : Basis m n, ∀ t : Fin m → ℚ,
      LinearIndependent ℚ A.col →
    ∀ x ∈ (Greedy.history A (Driver.rounds n) S (Rect.cost hs) n).support,
    ∀ us ∈ (ForestInput.moving (replay A x n).basis RecPlan.fair
      (NetCall.service S (Rect.cost hs)) c 4).support,
    ∀ z, Ready c A t x us z → z.pc = start S →
      Guest.Placed (compile (body family) c S Z) z.pc (body family c S Z z.pc) →
    let L := (cvpBits A t).length
    Supplies (compile (body family) c S Z) (family c S Z) c A t x z Z T (hi n L) (F n L)

variable {family : Family}

theorem pending (h : CallsPending family) : Pending (body family) := by
  intro c S Z ρ δ fit hs hz T K pos rateZ calls
  obtain ⟨hi,F,time,space,localCalls⟩ := h fit hs hz T K pos rateZ calls
  refine ⟨hi,F,time,space,?_⟩
  intro m n main A t full x hx us hu z ready pc site L
  have supply := localCalls m n main A t full x hx us hu z ready pc site
  rw [finish,← pc]
  exact consume ready full site supply

theorem quantitative_calls (h : CallsPending family) :
    Public.QuantitativeReduction (compile (body family)) := quantitative (pending h)

#print axioms handoff
#print axioms Ready.capacity_eq
#print axioms Ready.start_at_capacity
#print axioms consume
#print axioms body
#print axioms pending
#print axioms quantitative_calls
end CVPRelease.RoundStart
