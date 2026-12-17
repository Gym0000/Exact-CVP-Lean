module

public import FastersvpLean.CostModel.RAM

@[expose] public section


/-!
# Counted probabilistic computations
The joint law records the returned value and its operation count. Bounded iteration
charges its taken edges and exit explicitly. Error budgets concern only the value law.
-/

noncomputable section
namespace LinftySVP.Layered

structure Comp (α : Type*) where
  dist : PMF (α × ℕ)

namespace Comp
variable {α β γ : Type*}

def pure (a : α) : Comp α := ⟨PMF.pure (a, 0)⟩
def bind (c : Comp α) (f : α → Comp β) : Comp β :=
  ⟨c.dist.bind fun x => (f x.1).dist.map fun y => (y.1, x.2 + y.2)⟩
def tick (k : ℕ) : Comp Unit := ⟨PMF.pure ((), k)⟩
def pay (k : ℕ) (c : Comp α) : Comp α := (tick k).bind fun _ => c
@[simp] theorem pure_bind (a : α) (f : α → Comp β) : (pure a).bind f = f a := by
  cases h : f a with
  | mk d => simp [pure, bind, h, PMF.pure_bind]; exact PMF.map_id d
theorem bind_assoc (c : Comp α) (f : α → Comp β) (g : β → Comp γ) :
    (c.bind f).bind g = c.bind (fun a => (f a).bind g) := by
  simp [bind, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
    Nat.add_assoc]

@[simp] theorem dist_pay_pure (k : ℕ) (a : α) : (pay k (pure a)).dist = PMF.pure (a,k) := by
  simp [pay, tick, bind, pure, PMF.pure_map]
@[simp] theorem pay_pure_bind (k : ℕ) (a : α) (f : α → Comp β) :
    (pay k (pure a)).bind f = pay k (f a) := by
  simp [pay,bind_assoc]

@[simp] theorem pay_pay (k j : ℕ) (c : Comp α) : pay k (pay j c) = pay (k+j) c := by
  simp [pay, tick, bind, PMF.pure_bind, PMF.map_comp, Function.comp_def, Nat.add_assoc]

end Comp
end LinftySVP.Layered
