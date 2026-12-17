import ExactCVP.ReleasePeelRAMFrame

/-! # Amortized instruction bounds

Every setup, control transfer and adapter is included. The output term is
charged once at the root, with no product of row count and capacity.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, State → CPU, Program → Image,
  run → execute, bits → mag, addressBits → addrBits

namespace CVPRelease.PeelRAM
open LayerInit (Source Valid nextSource)


def rowRate (n j l : ℕ) := 36 + LayerJoin.stepRate n j l
def tickRate (n j l : ℕ) := (j+2)*rowRate n j l

def tickBound (a : Source) (B : ℕ) := (a.u+B+1)*tickRate a.n a.j a.table.pathBits

/-- Include one unit per visited level, including empty levels. -/
noncomputable def units (a : Source) (B : ℕ) :=
  traffic a a.j + (bottom a).u + (answer a B).length + a.j + 1

theorem next_widths (a : Source) :
    (nextSource a).table.coeffBits ≤ a.table.coeffBits ∧
    (nextSource a).table.pathBits ≤ a.table.pathBits := by
  have fit : EmitPairs.Widths a.table.coeffBits a.table.pathBits a.table.X a.table.R :=
    ⟨a.table.fits_coeff,a.table.path_bound⟩
  exact ⟨(nextSource a).table.coeffBits_le (fun i =>
    (fit.outputs (t := (LayerJoin.hits a.table).get i) (2*a.N)).1),
    (nextSource a).table.pathBits_le (fun i =>
    (fit.outputs (t := (LayerJoin.hits a.table).get i) (2*a.N)).2)⟩

theorem rate_mono {n j k l r : ℕ} (levels : k ≤ j) (paths : r ≤ l) :
    rowRate n k r ≤ rowRate n j l := by
  have := Nat.mul_le_mul_right n (Nat.add_le_add_right levels 2)
  unfold rowRate LayerJoin.stepRate RouteKeysRAM.levelBound RouteKeysRAM.rowBound
  omega

theorem next_rate (a : Source) :
    rowRate (nextSource a).n (nextSource a).j (nextSource a).table.pathBits ≤
      rowRate a.n a.j a.table.pathBits :=
  rate_mono (Nat.sub_le a.j 1) (next_widths a).2

theorem middle_ticks (a : Source) :
    LayerInit.middleBudget a + 10 ≤ (a.u+1)*rowRate a.n a.j a.table.pathBits := by
  have lem := LayerInit.middle_bound a
  rw [Nat.mul_add] at lem
  rw [rowRate,Nat.mul_add]
  omega

theorem root_ticks (a : Source) (B : ℕ) :
    3 + (2 + LayerInit.rootBudget a B) ≤
    (a.u+LayerInit.count a B+1)*rowRate a.n a.j a.table.pathBits := by
  have lem := LayerInit.root_bound a B
  rw [Nat.mul_add] at lem
  rw [rowRate,Nat.mul_add]
  omega

variable {a : Source} {j : ℕ}

theorem budget_step (level : a.j = j+1) (B : ℕ) :
    budget a B = (LayerInit.middleBudget a + 10) + budget (nextSource a) B := by
  rw [budget,budget,bottom_step level,next_level,level,loopBudget,Nat.add_sub_cancel,Nat.add_assoc]

theorem units_step (level : a.j = j+1) (B : ℕ) :
    units a B = a.u+1+units (nextSource a) B := by
  have cnt : (answer a B).length = (answer (nextSource a) B).length :=
    congrArg List.length (answer_step level B)
  rw [units,units,bottom_step level,cnt,next_level,level,traffic,Nat.add_sub_cancel]
  omega

theorem budget_units (a : Source) (B : ℕ) :
    budget a B ≤ units a B * rowRate a.n a.j a.table.pathBits := by
  induction level : a.j generalizing a with
  | zero =>
    have base : budget a B = 3 + (2 + LayerInit.rootBudget a B) := by
      rw [budget,bottom_zero level,level,loopBudget]
    have cnt : units a B = a.u + LayerInit.count a B + 1 := by
      rw [units,bottom_zero level,answer_length level,level,traffic,Nat.zero_add,Nat.add_zero]
    rw [base,cnt,← level]
    exact root_ticks a B
  | succ j ih =>
    have dep : (nextSource a).j = j := by rw [next_level,level,Nat.add_sub_cancel]
    have rest := ih (nextSource a) dep
    rw [← dep] at rest
    rw [← level,budget_step level,units_step level,Nat.add_mul]
    exact Nat.add_le_add (middle_ticks a) (rest.trans (Nat.mul_le_mul_left _ (next_rate a)))

theorem units_le (a : Source) (B : ℕ) :
    units a B ≤ 2*a.u + (answer a B).length + a.j + 1 := by
  have : traffic a a.j + 2*(bottom a).u ≤ 2*a.u := traffic_le a a.j
  unfold units
  omega

/-- The sharp version pays for the actual emitted count only. -/
theorem budget_actual (a : Source) (B : ℕ) :
    budget a B ≤ (2*a.u + (answer a B).length + a.j + 1) *
      rowRate a.n a.j a.table.pathBits :=
  (budget_units a B).trans (Nat.mul_le_mul_right _ (units_le a B))

theorem ticks_le (a : Source) (B : ℕ) : budget a B ≤ tickBound a B := by
  rw [tickBound,tickRate,← Nat.mul_assoc]
  refine (budget_actual a B).trans (Nat.mul_le_mul_right _ ?_)
  have := answer_le a B
  rw [Nat.mul_add (a.u+B+1) a.j 2,Nat.succ_mul (a.u+B) a.j]
  omega

variable {W : Window} {P : Image} {s z : CPU} {B k : ℕ}

theorem SplitRun.ticks (r : SplitRun W P a B s z k) : k ≤ tickBound a B :=
  r.returned.bound.trans (ticks_le a B)

theorem SplitRun.ticks_actual (r : SplitRun W P a B s z k) :
    k ≤ (2*a.u + (answer a B).length + a.j + 1) * rowRate a.n a.j a.table.pathBits :=
  r.returned.bound.trans (budget_actual a B)

#print axioms tickRate
#print axioms tickBound
#print axioms budget_actual
#print axioms ticks_le

end CVPRelease.PeelRAM
