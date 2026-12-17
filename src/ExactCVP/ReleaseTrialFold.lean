import ExactCVP.ReleasePaidFold
import ExactCVP.ReleaseTurnTable
import ExactCVP.ReleaseOnlineKeys

/-!
# Chronological billed trials, charged at the appropriate depth

Direct and paired calls have different prices. In particular the large
direct price must not be multiplied by the number of hot repetitions.
-/
noncomputable section
namespace CVPRelease.TrialFold
open LinftySVP.Algorithm (Program State Memory)
open TurnTable (Request requests interpret)
open FlagImage (Stage Local)
open Spec (Basis Coeff)
open CVP.Parameters (Schedule cold hot)
open CVPBase.Distance (squared)
open FirstFold (firstMin opick)
open PaidFold (Plan)
open OnlineLimit (improve)
open RSA.RAM.Lib (WordsAt)

structure Fees where
  direct : ℕ
  trial : ℕ
  fallback : ℕ
  done : ℕ

def fee (b : Fees) (r : Request) :=
  if r.kind = 1 then b.direct else if r.kind = 2 then b.trial else b.fallback

def bill (b : Fees) (c h N : ℕ) :=
  c*b.direct + (b.fallback+c*(h*(N*b.trial))) + b.done

theorem prices (b : Fees) (X c Y h N : ℕ) :
    ((requests X c Y h N).map (fee b)).sum + b.done = bill b c h N := by
  have inner (i : ℕ) (is : List ℕ) :
      ((is.flatMap fun j => List.replicate N (TurnTable.trial X Y i j)).map (fee b)).sum =
        is.length * (N*b.trial) := by
    induction is with
    | nil => simp
    | cons j js ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_replicate,
        List.sum_replicate,List.length_cons,Nat.succ_mul]
      simp [fee,TurnTable.trial,add_comm]
  have outer (is : List ℕ) :
      ((is.flatMap fun i => (List.range h).flatMap fun j =>
        List.replicate N (TurnTable.trial X Y i j)).map (fee b)).sum =
        is.length * (h*(N*b.trial)) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih,inner,List.length_range,
        List.length_cons,Nat.succ_mul,add_comm]
  rw [requests,List.map_append,List.sum_append,List.map_cons,List.sum_cons,outer,
    List.length_range,List.map_map]
  have one : fee b ∘ TurnTable.direct X = fun _ => b.direct := rfl
  rw [one,List.map_const',List.length_range,List.sum_replicate]
  rfl

variable {m n : ℕ}

def act (A : Basis m n) (t : Fin m → ℚ) (v u : Memory) (search : Warm.Search n PMF) :=
  interpret u (GridArgs.directCall A t RecPlan.fair v ∘ GridSolve.decode)
    (fun x y => GridArgs.hotTrial A t RecPlan.fair v search
      (GridArgs.margin v (GridSolve.decode x)) (GridSolve.decode y)) (PMF.pure 0)

abbrev Ready (n : ℕ) := List Request → Option (Coeff n) → State → Prop
abbrev End (n : ℕ) := Coeff n → State → Prop

def plan (P : Program) (A : Basis m n) (t : Fin m → ℚ)
    (v u : Memory) (search : Warm.Search n PMF) (b : Fees)
    (input : Ready n) (finish : End n) :
    Plan Request (Coeff n) (Option (Coeff n)) (Coeff n) where
  host := P
  draw := act A t v u search
  update := fun a y => improve A t a (some y)
  finish := fun a => a.getD 0
  cost := fee b
  close := b.done
  input := input
  output := finish

theorem pick (A : Basis m n) (t : Fin m → ℚ) (xs : List (Coeff n)) (a : Option (Coeff n)) :
    xs.foldl (fun z y => improve A t z (some y)) a =
      opick (squared A t) a (firstMin (squared A t) xs) := by
  induction xs generalizing a with
  | nil => simp [firstMin]
  | cons x xs ih =>
    rw [List.foldl_cons,ih,improve,FirstFold.opick_assoc]
    rfl

theorem reference (P : Program) (A : Basis m n) (t : Fin m → ℚ)
    (v u : Memory) (search : Warm.Search n PMF) (b : Fees) (input : Ready n) (finish : End n) :
    (plan P A t v u search b input finish).reference (TurnTable.read u) none =
      (FirstFold.seqP (TurnTable.actions u (GridArgs.directCall A t RecPlan.fair v)
        (fun x => GridArgs.hotTrial A t RecPlan.fair v search (GridArgs.margin v x)) 0)).map
          (CleanList.choose A t) := by
  simp only [Plan.reference,plan,pick,FirstFold.opick_none_left]
  exact congrArg (fun f => PMF.map f _) (funext (fun l => (GridOrder.choose_eq A t l).symm))

theorem execute (P : Program) (A : Basis m n) (t : Fin m → ℚ) (v u : Memory)
    (search : Warm.Search n PMF) (b : Fees) (input : Ready n) (finish : End n)
    (h : (plan P A t v u search b input finish).Implementation) (z : State)
    (entry : input (TurnTable.read u) none z) {X c Y l N f : ℕ}
    (table : TurnTable.Result X c Y l N f u) :
    ∃ μ, Stage P z (bill b c l N)
      ((FirstFold.seqP (TurnTable.actions u (GridArgs.directCall A t RecPlan.fair v)
        (fun x => GridArgs.hotTrial A t RecPlan.fair v search (GridArgs.margin v x)) 0)).map
          (CleanList.choose A t)) finish μ := by
  obtain ⟨μ,run⟩ := Plan.execute _ h _ _ _ entry
  rw [reference] at run
  have eq : (plan P A t v u search b input finish).price (TurnTable.read u) = bill b c l N := by
    rw [table.read_eq];exact prices b X c Y l N
  rw [eq] at run
  exact ⟨μ,run⟩

#print axioms prices
#print axioms pick
#print axioms reference
#print axioms execute
end CVPRelease.TrialFold
