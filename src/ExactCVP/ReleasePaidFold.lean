import ExactCVP.ReleaseFlagStage
import ExactCVP.ReleaseFirstFold
import ExactCVP.ReleaseSplitForest

/-!
# Sequential execution with an accumulator and nonuniform per-item prices

The chronological list and partial result are proof indices. One step
can use an arbitrary physical caller state and a variable number of ticks.
The next step has to work at every supported return, at its actual PC.
-/
noncomputable section
namespace CVPRelease.PaidFold
open LinftySVP.Algorithm (Program State)
open CVPRelease.Flow (Exit)
open FlagImage (Local Stage)
open FirstFold (seqP)
open GDD.Prob (iidList iidList_zero iidList_succ)

variable {ι α σ β : Type}

structure Plan (ι α σ β : Type) where
  host : Program
  draw : ι → PMF α
  update : σ → α → σ
  finish : σ → β
  cost : ι → ℕ
  close : ℕ
  input : List ι → σ → State → Prop
  output : β → State → Prop

namespace Plan
variable (p : Plan ι α σ β)

def price (xs : List ι) := (xs.map p.cost).sum + p.close

def reference (xs : List ι) (a : σ) :=
  (seqP (xs.map p.draw)).map fun ys => p.finish (ys.foldl p.update a)

theorem start (a : σ) : p.reference [] a = PMF.pure (p.finish a) := by
  rw [reference,List.map_nil,seqP,PMF.pure_map];rfl

theorem next (i : ι) (is : List ι) (a : σ) :
    p.reference (i::is) a =
      (p.draw i).bind fun y => p.reference is (p.update a y) := by
  simp only [reference,List.map_cons,seqP,PMF.map_bind,PMF.pure_map,List.foldl_cons]
  rfl

structure Implementation : Prop where
  done : ∀ s a, p.input [] a s →
    ∃ z, Local p.host s z p.close ∧ p.output (p.finish a) z
  visit : ∀ i is s a, p.input (i::is) a s →
    ∃ μ, Stage p.host s (p.cost i) (p.draw i) (fun x => p.input is (p.update a x)) μ

theorem execute (h : p.Implementation) (is : List ι) (a : σ) (s : State)
    (r : p.input is a s) :
    ∃ μ, Stage p.host s (p.price is) (p.reference is a) p.output μ := by
  induction is generalizing a s with
  | nil =>
    obtain ⟨z,path,endAt⟩ := h.done s a r
    rw [price,List.map_nil,List.sum_nil,zero_add,start]
    exact Stage.point path _ endAt
  | cons i is ih =>
    obtain ⟨μ,stage⟩ := h.visit i is s a r
    have add : p.price (i::is) = p.cost i + p.price is := by
      rw [price,price,List.map_cons,List.sum_cons,Nat.add_assoc]
    rw [add,next]
    exact stage.follow (fun x => p.reference is (p.update a x))
      (fun y _ q => ih _ y.state q)

end Plan

theorem repeat_draw (p : PMF α) (r : ℕ) : seqP (List.replicate r p) = iidList p r := by
  induction r with
  | zero => rw [List.replicate_zero,seqP,iidList_zero]
  | succ r ih => rw [List.replicate_succ,seqP,ih,iidList_succ];rfl

theorem accumulate (xs : List (List α)) (past : List α) :
    xs.foldl (· ++ ·) past = past ++ xs.flatten := by
  induction xs generalizing past with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih,List.flatten_cons,List.append_assoc]

def trees (P : Program) (p : PMF (List α)) (unit close : ℕ)
    (input : ℕ → List α → State → Prop) (output : List α → State → Prop) :
    Plan Unit (List α) (List α) (List α) where
  host := P
  draw := fun _ => p
  update := (· ++ ·)
  finish := id
  cost := fun _ => unit
  close := close
  input := fun is => input is.length
  output := output

theorem forest (P : Program) (p : PMF (List α)) (r unit close : ℕ)
    (input : ℕ → List α → State → Prop) (output : List α → State → Prop)
    (stop : ∀ s a, input 0 a s → ∃ z, Local P s z close ∧ output a z)
    (tree : ∀ k s a, input (k+1) a s →
      ∃ μ, Stage P s unit p (fun x => input k (a++x)) μ)
    (s : State) (entry : input r [] s) :
    ∃ μ, Stage P s (r*unit+close) ((iidList p r).map List.flatten) output μ := by
  let q := trees P p unit close input output
  have run : q.Implementation := ⟨stop,fun _ is z a => tree is.length z a⟩
  have start : q.input (List.replicate r ()) [] s := by
    change input (List.replicate r ()).length [] s
    rwa [List.length_replicate]
  have eq : q.reference (List.replicate r ()) [] = (iidList p r).map List.flatten := by
    simp only [q,trees,Plan.reference,List.map_replicate,repeat_draw,accumulate,
      List.nil_append,id_eq]
  have price : q.price (List.replicate r ()) = r*unit+close := by
    simp [q,trees,Plan.price]
  rw [← price,← eq]
  exact q.execute run _ _ _ start

#print axioms Plan.next
#print axioms Plan.execute
#print axioms forest
end CVPRelease.PaidFold
