import ExactCVP.ReleaseTrialAggregateWalk

/-!
# Discharging the scheduling part of TrialGate

The only new code composition is the existing table followed by the
caller's worker. The worker supplies its local visit and close contracts
and places the answer below its frontier. The public time and destination
width are conclusions.
-/
namespace CVPRelease.TrialAggregate

open CVP.Parameters (Schedule Cost Fits HasRate alpha)
open LinftySVP.Algorithm (Program State WellFormed)
open Spec (Basis Coeff cvpBits)
open LargeGate (Main)
open Greedy (replay)
open FlagImage (Stage)
open TurnTable (Request read)

def body (worker : Main) : Main :=
  fun c S Z pc => TurnTable.code pc ++ worker c S Z (pc+57)

def compile (worker : Main) := TrialGate.compile (body worker)

variable {m n L X Y f pc : ℕ} {c : Schedule} {A B : Basis m n}
    {s z : State} {P S Z : Program} {x : Greedy.Tapes n} {q : Policy}
    {t : Fin m → ℚ} {us : List (Coeff n)} {which : List Request → Port}
    {last : Port} {T : ℕ → ℕ} {worker : Main}

/-- The output row and transformation are physical. Only an address
comparison is required of the close, with no global bit bound. -/
structure Returned (pc L : ℕ) (U : Tiny.Change n) (last : Port)
    (v : Coeff n) (s : State) : Prop where
  exit : s.pc = pc
  live : s.halted = false
  well : WellFormed s
  place : ∃ u src dst : ℕ, 258 ≤ u ∧ 258 ≤ src ∧ u+n*n ≤ dst ∧ src+n ≤ dst ∧
    dst ≤ cursor last s ∧
    s.mem 240 = (n:ℤ) ∧ s.mem 242 = (L:ℤ) ∧ s.mem 245 = (u:ℤ) ∧
    s.mem 202 = (src:ℤ) ∧ s.mem 204 = (dst:ℤ) ∧
    Edge.TableAt s.mem u U ∧ Edge.RowAt s.mem src v

theorem Returned.reached {U : Tiny.Change n} {v : Coeff n} {F : ℕ}
    (h : Returned pc L U last v s) (bits : (cursor last s).size ≤ F) :
    SearchFork.reached pc L F U v s := by
  obtain ⟨u,i,j,hu,hi,h1,h2,le,data⟩ := h.place
  exact ⟨h.exit,h.live,h.well,u,i,j,hu,hi,h1,h2,(Nat.size_le_size le).trans bits,data⟩

/-- At any placement the output width follows from the local steps.
The host can resume at the actual tick count of each supported exit. -/
theorem Built.finish (ready : Positions.Ready c B t x us s)
    (h : Built c (replay B x n).basis L P s z X Y f)
    (visits : Visits q L P s z (replay B x n).basis t c Z T which last
      (Returned pc L (replay B x n).change last)) :
    ∃ ν, Stage P s (combined c q s.pc n L)
      (Positions.walk (replay B x n).basis t s.mem c Z T)
      (SearchFork.reached pc L (width c q (initial c) n L) (replay B x n).change) ν := by
  obtain ⟨μ,_,stage,bounds⟩ := h.walk ready visits
  refine ⟨_,stage.segment,stage.law,?_⟩
  intro y hy
  obtain ⟨ret,time⟩ := stage.post y hy
  obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  exact ⟨ret.reached (bounds w hw).1,time⟩

theorem worker_site (h : Built c A L P s z X Y f)
    (here : Guest.Placed P s.pc (body worker c S Z s.pc)) :
    Guest.Placed P z.pc (worker c S Z z.pc) := by
  unfold body at here
  have tail := Compile.placed_right here
  rw [TurnTable.code_length,← h.placed.pc] at tail
  exact tail

/-- Local obligation in the public regime. The service hypotheses are
exactly those available at TrialGate. No aggregate estimate is required
of the worker, even for its returned destination. -/
def Work (worker : Main) : Prop :=
  ∀ {c : Schedule} {S Z : Program} {ρ δ : ℝ},
    Fits c ρ δ → ∀ hs : Spec.ExactSVP S ρ, Spec.Triangle Z δ →
    ∀ T K, 0 < (K:ℕ) → (∀ P : ℕ, 2 ≤ P → ((T P:ℕ):ℝ) ≤ K * (P:ℝ)^((3:ℝ)-δ)) →
    Signed.Calls Z T →
    ∃ q, Valid c q ∧
    ∀ m n, Regime.main c n = true → ∀ B : Basis m n, ∀ t : Fin m → ℚ,
      LinearIndependent ℚ B.col →
    ∀ x ∈ (Greedy.history B (Driver.rounds n) S (Rect.cost hs) n).support,
    ∀ us ∈ (ForestInput.moving (replay B x n).basis RecPlan.fair
      (NetCall.service S (Rect.cost hs)) c 4).support,
    ∀ s, Positions.Ready c B t x us s → s.pc = TrialGate.start S →
    let L := (cvpBits B t).length
    ∀ z X Y f, Built c (replay B x n).basis L (compile worker c S Z) s z X Y f →
      Guest.Placed (compile worker c S Z) z.pc (worker c S Z z.pc) →
      ∃ which last, Visits q L (compile worker c S Z) s z (replay B x n).basis t c Z T which last
        (Returned (TrialGate.finish (body worker) c S Z) L (replay B x n).change last)

theorem pending (h : Work worker) : TrialGate.Pending (body worker) := by
  intro c S Z ρ δ fit hs hz T K pos rate calls
  obtain ⟨q,v,localWork⟩ := h fit hs hz T K pos rate calls
  refine ⟨_,_,combined_rate fit v (TrialGate.start S),v.width_rate fit (initial_rate fit),?_⟩
  intro m n main B t full x hx us support s ready start here L
  have site : Guest.Placed (compile worker c S Z) s.pc (TurnTable.code s.pc) :=
    Compile.placed_left here
  obtain ⟨z,X,Y,f,built⟩ := build full hx ready site
  obtain ⟨which,last,visits⟩ := localWork m n main B t full x hx us support s ready start
    z X Y f built (worker_site built here)
  have path := built.finish ready visits
  rw [start] at path
  exact path

theorem quantitative (h : Work worker) : Public.QuantitativeReduction (compile worker) :=
  TrialGate.quantitative (pending h)

theorem reduction (h : Work worker) : Spec.Reduction (compile worker) :=
  TrialGate.reduction (pending h)

#print axioms body
#print axioms compile
#print axioms Returned.reached
#print axioms Built.finish
#print axioms worker_site
#print axioms pending
#print axioms quantitative
#print axioms reduction

end CVPRelease.TrialAggregate
