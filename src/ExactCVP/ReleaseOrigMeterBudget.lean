import ExactCVP.ReleaseOrigMeterPorts

/-!
# Paying the original call

The only external price inequality concerns the switch at the exact four
published bases. The direct interface uses this inequality at the supported
child. A second interface supplies all operand bounds to a pricing theorem.
-/

namespace CVPRelease.OrigMeter

open LinftySVP.Algorithm (State Program)
open RootReturn (Data)
open ListSpine (children law variance ceiling Entry RootBudget)
open OriginalCast (widen basis child)
open SpineBudget (rowLimit listVolume)

variable {m n H g G grow w v f ch pc L b U : ℕ} {D : Data m n} {C : children D}
  {s : State} {P : Program} {hd : 15*D.d ≤ n}

/-- One per-item estimate, including the child-count branch, its actual
targets and the full host length. The two arms use the same unit. -/
def TreeAt (hd : 15*D.d ≤ n) (C : children D) (f L pc U : ℕ) : Prop :=
  ForestSwitch.price (forestArgs D C f) (basis (widen hd) D.A) D.t (variance D)
    (child (widen hd) D.A (variance D) C) true (outputs D C f) L (pc+5459+760) ≤
      listVolume n D.d D.a * U

/-- Uniform only over the supported child and the possible incoming frontier.
Neither the location of the old child nor a memory occurs in the price. -/
def TreeBound (hd : 15*D.d ≤ n) (H g G grow L pc U : ℕ) : Prop :=
  ∀ C ∈ (law D).support, ∀ f, H+14 ≤ f → f ≤ ceiling D H g G grow →
    TreeAt hd C f L pc U

/-- A convenient interface to a forest theorem that takes input widths. -/
def TreeRule (hd : 15*D.d ≤ n) (H g G grow L pc b U : ℕ) : Prop :=
  ∀ C ∈ (law D).support, ∀ f, H+14 ≤ f → f ≤ ceiling D H g G grow →
    SwitchInputs hd C f L pc b → TreeAt hd C f L pc U

/-- Expose the price inequality in precisely the argument order of the
second summand of OriginalCast.charge. -/
theorem tree_iff (ctx : Context hd f G C) :
    TreeAt hd C f L pc U ↔
      ForestSwitch.price (OriginalCast.request ctx) (basis (widen hd) D.A) D.t (variance D)
        (child (widen hd) D.A (variance D) C) true (actualPorts ctx) L (pc+5459+760) ≤
          SpineBudget.volume (OriginalCast.request ctx) * U := by
  rw [price_eq]
  rfl

/-- Every frontier in the advertised interval has a valid context. -/
theorem context (h : Entry D H g G s) (C : children D) (lo : H+14 ≤ f) :
    Context h.split f G C := by
  have high := h.start
  have endAt := h.extent
  refine ⟨OriginalCast.cut_le ..,show 265 ≤ f by omega,by omega,?_⟩
  change G + CacheRAM.cells (OriginalCast.width n D.d) ≤ f
  rw [widen h.split]
  omega

/-- The numerical bounds can use f itself as the upper bound on the old
child pointer. The switch reads the newly published ports and takes no
old child address as an argument. -/
theorem tree_bound (h : Entry D H g G s) (data : Fields D w) (words : ChildFields D w)
    (loc : Site H grow s.pc L v)
    (tree : TreeRule h.split H g G grow L s.pc (switchWidth n D.a w v) U) :
    TreeBound h.split H g G grow L s.pc U := by
  intro C mem f lo hi
  apply tree C mem f lo hi
  have coeff := words C mem
  have bounds := prefix_bounds h data loc mem coeff lo hi (ch := f) le_rfl
  exact switch_inputs h data loc mem coeff (context h C lo) bounds

/-- Sum of the one shared prefix and the forest. There is no product of
the number of children with the repetition count. -/
def work (n d a w v U : ℕ) :=
  (rowLimit n d + 1)*prefixUnit n a w v + listVolume n d a * U

/-- The total is relative to H. Only the first summand uses auxiliary growth. -/
def allowance (n d a w grow : ℕ) :=
  before n grow + reserve n d a (spaceWidth n w)

theorem charge_le (ctx : Context hd f G C) (bounds : PrefixBounds hd f g ch G C pc b)
    (tree : TreeAt hd C f L pc U) :
    OriginalCast.charge ctx D.t g ch L (pc+5459) ≤
      (C.length+1)*LayerPrice.R b + listVolume n D.d D.a * U := by
  rw [charge_eq]
  exact Nat.add_le_add (prefix_le ctx bounds) tree

/-- A time estimate at the live frontier, without any control-flow or
machine execution assumption. -/
theorem work_le (h : Entry D H g G s) (ok : Allowed D) (data : Fields D w)
    (loc : Site H grow s.pc L v) (mem : C ∈ (law D).support) (words : Signed C w)
    (lo : H+14 ≤ f) (hi : f ≤ ceiling D H g G grow) (hc : ch ≤ f)
    (ctx : Context h.split f G C) (tree : TreeAt h.split C f L s.pc U) :
    OriginalCast.charge ctx D.t g ch L (s.pc+5459) ≤ work n D.d D.a w v U := by
  have bounds := prefix_bounds h data loc mem words lo hi hc
  exact (charge_le ctx bounds tree).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ (supported_length ok mem))) _)

/-- The space estimate needs no site, child coefficients or tree price. -/
theorem advance_le (h : Entry D H g G s) (ok : Allowed D) (data : Fields D w)
    (mem : C ∈ (law D).support) (hi : f ≤ ceiling D H g G grow) :
    f + OriginalCast.extra h.split D.A D.t (variance D) D.a C ≤
      H + allowance n D.d D.a w grow := by
  rw [allowance,← Nat.add_assoc]
  exact Nat.add_le_add (hi.trans (ceiling_le ..))
    (extra_of_fields data h.save.inputs.valid.2 h.full h.positiveWidth h.split ok mem)

/-- The RootBudget quantifiers are left unchanged, including the literal
seed, both endpoints for f and a child pointer equal to the frontier. -/
theorem rootBudget_at (h : Entry D H g G s) (ok : Allowed D) (data : Fields D w)
    (words : ChildFields D w) (loc : Site H grow s.pc P.length v)
    (tree : TreeBound h.split H g G grow P.length s.pc U) :
    RootBudget h P grow (work n D.d D.a w v U) (allowance n D.d D.a w grow) := by
  intro C mem f ch lo hi _ hc ctx
  exact ⟨work_le h ok data loc mem (words C mem) lo hi hc ctx (tree C mem f lo hi),
    advance_le h ok data mem hi⟩

/-- Supply the bit estimates and fit for either switch arm to the tree theorem. -/
theorem rootBudget_of_rule (h : Entry D H g G s) (ok : Allowed D) (data : Fields D w)
    (words : ChildFields D w) (loc : Site H grow s.pc P.length v)
    (tree : TreeRule h.split H g G grow P.length s.pc (switchWidth n D.a w v) U) :
    RootBudget h P grow (work n D.d D.a w v U) (allowance n D.d D.a w grow) :=
  rootBudget_at h ok data words loc (tree_bound h data words loc tree)

/-- The concrete site bound can always be computed from the four external
numbers. The space allowance is unchanged when the host or base changes. -/
theorem rootBudget (h : Entry D H g G s) (ok : Allowed D) (data : Fields D w)
    (words : ChildFields D w) (tree : TreeBound h.split H g G grow P.length s.pc U) :
    RootBudget h P grow
      (work n D.d D.a w (siteWidth H grow s.pc P.length) U)
      (allowance n D.d D.a w grow) :=
  rootBudget_at h ok data words (site ..) tree

#print axioms work
#print axioms allowance
#print axioms context
#print axioms tree_iff
#print axioms tree_bound
#print axioms charge_le
#print axioms work_le
#print axioms advance_le
#print axioms rootBudget_at
#print axioms rootBudget_of_rule
#print axioms rootBudget

end CVPRelease.OrigMeter
