import ExactCVP.ReleaseTurnWinnerAccount

/-!
# Using the fixed update as a continuation of sampled trials

The caller supplies a charged trial at each reachable cursor. Its postcondition
ends before the update. The update's frame and fallthrough PC suffice to
reestablish caller control. The sampled list and all physical addresses below
are proof indices, so the scan never writes a log of earlier answers.
-/
namespace CVPRelease.TurnWinner

open LinftySVP.Algorithm (Program State Memory WellFormed bits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open Spec (Basis Coeff)
open ScoreFold (Row)
open FirstFold (seqP)
open FlagImage (Local Stage)

variable {m n F E R u : ℕ} {B : Basis m n} {t : Fin m → ℚ}
  {s a : State} {xs : List (Row n)} {acts : List (PMF (Coeff n))} {law : PMF (Coeff n)}

theorem stay {P : Program} (live : s.halted = false) : Local P s s 0 :=
  ⟨⟨0,le_rfl,rfl⟩,le_rfl,live⟩

theorem raise_credit {P : Program} {k l : ℕ} (h : Local P s a k) (le : k ≤ l) :
    Local P s a l := by
  obtain ⟨i,step,eq⟩ := h.run
  exact ⟨⟨i,step.trans le,eq⟩,h.time.trans (Nat.add_le_add_left le _),h.live⟩

/-- All placements are in one fixed surrounding program. The caller can
specialize control to the reachable suffixes of a particular ordered grid. -/
structure Driver (n : ℕ) where
  host : Program
  top : ℕ
  limit : ℕ
  width : ℕ
  signed : ℕ
  inputLength : ℕ
  changeBase : ℕ
  change : Tiny.Change n
  control : List (PMF (Coeff n)) → ℕ → State → Prop
  trialFee : PMF (Coeff n) → ℕ
  exitFee : ℕ
  finishPC : ℕ

namespace Driver

variable {D : Driver n}

def unit (D : Driver n) (m : ℕ) := fee D.top D.limit D.width D.signed m n

def cost (D : Driver n) (m : ℕ) (acts : List (PMF (Coeff n))) :=
  (acts.map D.trialFee).sum + acts.length * D.unit m

theorem cost_cons (D : Driver n) (m : ℕ) (law : PMF (Coeff n)) (acts : List (PMF (Coeff n))) :
    D.cost m (law::acts) = (D.trialFee law + D.unit m) + D.cost m acts := by
  rw [cost,cost,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
  omega

/-- Invariant at the next caller control point. -/
structure Ready (D : Driver n) (B : Basis m n) (t : Fin m → ℚ) (acts : List (PMF (Coeff n)))
    (F : ℕ) (xs : List (Row n)) (s : State) : Prop where
  control : D.control acts F s
  live : s.halted = false
  well : WellFormed s
  bound : F ≤ D.top
  history : History F D.width B t xs s.mem
  table : ChangeAt D.inputLength F D.changeBase D.change s.mem

/-- A trial hands over a real row and a placement. The resume condition
only concerns control after falling through with the documented frame. -/
def Supplied (D : Driver n) (B : Basis m n) (t : Fin m → ℚ) (tail : List (PMF (Coeff n)))
    (F : ℕ) (s : State) (y : Coeff n) (a : State) : Prop :=
  ∃ E p q r, Recovery F E s.mem a.mem ∧ Args E D.width p q B t (r,y) a.mem ∧
    E ≤ D.top ∧ bits (a.mem 220) ≤ D.signed ∧
    (∀ i, 240 ≤ i → i ≤ 245 → a.mem i = s.mem i) ∧
    (∀ i, 258 ≤ i → i < F → a.mem i = s.mem i) ∧
    a.halted = false ∧ At D.host a.pc (code a.pc) ∧ a.pc + 63 ≤ D.limit ∧
    ∀ b : State, b.pc = a.pc+63 → b.halted = false →
      SameOutside (writes.erase 220) a.mem b.mem → b.mem 212 = (E : ℤ) → D.control tail E b

/-- The external obligation for dispatch and caller recovery. The budget
here covers only that part of a visit. -/
def Trials (D : Driver n) (B : Basis m n) (t : Fin m → ℚ) : Prop :=
  ∀ law tail F xs s, D.Ready B t (law :: tail) F xs s →
    ∃ μ, Stage D.host s (D.trialFee law) law (D.Supplied B t tail F s) μ

/-- Execute the deterministic continuation at the actual exit of a trial.
Only the coefficients are visible in the probability law. -/
theorem sample (trials : D.Trials B t) (start : D.Ready B t (law :: acts) F xs s) :
    ∃ μ, Stage D.host s (D.trialFee law + D.unit m) law
      (fun y b => ∃ E r, D.Ready B t acts E (xs ++ [(r,y)]) b) μ := by
  obtain ⟨μ,draw⟩ := trials _ _ _ _ _ start
  nth_rw 2 [← PMF.map_id law]
  apply draw.next id
  intro e he supply
  obtain ⟨E,p,q,r,recov,arg,top,save,bank,prior,live,here,lim,resume⟩ := supply
  obtain ⟨b,paid,mv,out,next⟩ := start.history.visit recov le_rfl arg save live here lim
  have well := Verdict.run_wellFormed D.host _ start.well (draw.segment.physical e he)
  have ctrl := resume b paid.next mv.live out.finalFrame out.frontier
  exact ⟨b,raise_credit mv (fee_mono top le_rfl le_rfl le_rfl),E,r,ctrl,mv.live,
    mv.well well,top,next,(start.table.keep recov.larger bank prior).update out⟩

/-- At the end of a suffix, the observations are exactly its physical
rows in visit order. The prefix is carried through the same cache. -/
def Collected (D : Driver n) (B : Basis m n) (t : Fin m → ℚ) (xs : List (Row n))
    (ys : List (Coeff n)) (s : State) : Prop :=
  ∃ F zs, List.map Prod.snd zs = ys ∧ D.Ready B t [] F (xs ++ zs) s

theorem collect (trials : D.Trials B t) (start : D.Ready B t acts F xs s) :
    ∃ μ, Stage D.host s (D.cost m acts) (seqP acts) (D.Collected B t xs) μ := by
  induction acts generalizing F xs s with
  | nil =>
    have out : D.Collected B t xs [] s := ⟨F,[],rfl,by rw [List.append_nil]; exact start⟩
    simp only [cost,List.map_nil,List.sum_nil,List.length_nil,Nat.zero_mul,Nat.add_zero,seqP]
    exact Stage.point (stay start.live) _ out
  | cons law tail ih =>
    obtain ⟨μ,first⟩ := sample trials start
    rw [cost_cons,seqP]
    refine first.follow (fun y => (seqP tail).map (List.cons y)) ?_
    intro e _ ready
    obtain ⟨E,r,ok⟩ := ready
    obtain ⟨ν,rest⟩ := ih ok
    have mapped : ∃ ρ, Stage D.host e.state (D.cost m tail + 0)
        ((seqP tail).map (List.cons e.value)) (D.Collected B t xs) ρ := by
      apply rest.next
      intro f _ done
      obtain ⟨H,zs,obs,last⟩ := done
      refine ⟨f.state,stay last.live,H,(r,e.value)::zs,?_,?_⟩
      · rw [List.map_cons,obs]
      · rw [List.append_assoc,List.singleton_append] at last
        exact last
    exact mapped

theorem seq_length {α : Type} {ps : List (PMF α)} {ys : List α}
    (h : ys ∈ (seqP ps).support) : ys.length = ps.length := by
  induction ps generalizing ys with
  | nil =>
    rw [seqP,PMF.mem_support_pure_iff] at h
    rw [h]; rfl
  | cons p ps ih =>
    rw [seqP] at h
    obtain ⟨y,_,hs⟩ := (PMF.mem_support_bind_iff ..).mp h
    obtain ⟨zs,hz,hy⟩ := (PMF.mem_support_bind_iff ..).mp hs
    rw [PMF.mem_support_pure_iff] at hy
    rw [hy,List.length_cons,ih hz,List.length_cons]

#print axioms cost_cons
#print axioms sample
#print axioms collect
#print axioms seq_length

end Driver
end CVPRelease.TurnWinner
