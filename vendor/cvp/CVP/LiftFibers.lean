module

public import CVP.ParityLift
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The same parity representatives split two different subgroups

The quotient is taken inside A. A representative and a doubled vector
parametrize A + 2G, while restricting the vector to the inverse image of
A under doubling parametrizes A itself. This keeps the summation indices
the same on both sides of a mass comparison.
-/

@[expose] public section
noncomputable section
namespace CVP.ParityLift

variable {G : Type*} [AddCommGroup G] (A : AddSubgroup G)

/-- A choice of representatives for the classes of D that meet A. -/
abbrev Cosets (D : AddSubgroup G) := A ⧸ D.comap A.subtype

def representative (D : AddSubgroup G) (i : Cosets A D) : A := i.out

theorem cover (D : AddSubgroup G) (a : A) :
    ∃ i : Cosets A D, (a:G) - representative A D i ∈ D := by
  let i := QuotientAddGroup.mk' (D.comap A.subtype) a
  refine ⟨i,?_⟩
  change a - representative A D i ∈ D.comap A.subtype
  exact QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq i).symm

theorem unique (D : AddSubgroup G) (i j : Cosets A D)
    (h : (representative A D i:G) - representative A D j ∈ D) : i = j := by
  have he : (QuotientAddGroup.mk' (D.comap A.subtype)) i.out =
      QuotientAddGroup.mk' (D.comap A.subtype) j.out :=
    QuotientAddGroup.eq_iff_sub_mem.mpr h
  exact (Quotient.out_eq i).symm.trans (he.trans (Quotient.out_eq j))

abbrev Digits := Cosets A (twice G).range

def tag (i : Digits A) : G := representative A (twice G).range i

/-- Both decompositions have the same injectivity proof. -/
theorem separate (hd : Function.Injective (twice G)) {i j : Digits A} {y z : G}
    (he : tag A i + (y+y) = tag A j + (z+z)) : i = j ∧ y = z := by
  have hij : i = j := by
    refine unique A _ i j ⟨z-y, ?_⟩
    change twice G (z-y) = tag A i - tag A j
    rw [map_sub]
    change (z+z)-(y+y) = tag A i - tag A j
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (z+z), he])
  subst j
  exact ⟨rfl, hd (add_left_cancel he)⟩

def joined (p : Digits A × G) : parity A :=
  ⟨tag A p.1 + (p.2+p.2),
    (mem_parity A _).mpr ⟨representative A _ p.1, p.2, rfl⟩⟩

def original (p : Digits A × half A) : A :=
  ⟨tag A p.1 + ((p.2:G)+p.2), A.add_mem (representative A _ p.1).property p.2.property⟩

theorem joined_bijective (hd : Function.Injective (twice G)) :
    Function.Bijective (joined A) := by
  constructor
  · intro p q he
    obtain ⟨a,b⟩ := separate A hd (i := p.1) (j := q.1) (y := p.2) (z := q.2)
      (congrArg Subtype.val he)
    exact Prod.ext a b
  · rintro ⟨x,hx⟩
    obtain ⟨a,y,rfl⟩ := (mem_parity A x).mp hx
    obtain ⟨i,z,hz⟩ := cover A (twice G).range a
    refine ⟨(i,z+y),Subtype.ext ?_⟩
    change z+z = (a:G)-tag A i at hz
    change tag A i + (z+y+(z+y)) = (a:G) + (y+y)
    rw [add_add_add_comm z y z y, hz]
    abel

theorem original_bijective (hd : Function.Injective (twice G)) :
    Function.Bijective (original A) := by
  constructor
  · intro p q he
    obtain ⟨a,b⟩ := separate A hd (i := p.1) (j := q.1) (y := p.2) (z := q.2)
      (congrArg Subtype.val he)
    exact Prod.ext a (Subtype.ext b)
  · intro x
    obtain ⟨i,y,hy⟩ := cover A (twice G).range x
    change y+y = (x:G) - tag A i at hy
    have h : y ∈ half A := by
      rw [mem_half,hy]
      exact A.sub_mem x.property (representative A _ i).property
    refine ⟨(i,⟨y,h⟩),Subtype.ext ?_⟩
    change tag A i + (y+y) = (x:G)
    rw [hy, add_sub_cancel]

def total (f : G → ℝ) := ∑' a : A, f a

def Bounds (f : G → ℝ) (l u : ℝ) : Prop :=
  l * (∑' x, f x) ≤ A.index * total A f ∧
  (A.index:ℝ) * total A f ≤ u * ∑' x, f x

theorem step (hd : Function.Injective (twice G)) {f : G → ℝ} (hf : Summable f)
    {l u : ℝ} (h : ∀ i : Digits A, Bounds (half A) (fun y => f (tag A i + (y+y))) l u) :
    l * total (parity A) f ≤ (half A).index * total A f ∧
    ((half A).index:ℝ) * total A f ≤ u * total (parity A) f := by
  let e := Equiv.ofBijective _ (joined_bijective A hd)
  let d := Equiv.ofBijective _ (original_bijective A hd)
  let F := fun p : Digits A × G => f (e p : G)
  let H := fun p : Digits A × half A => f (d p : G)
  have sf : Summable F := (hf.comp_injective Subtype.val_injective).comp_injective e.injective
  have sh : Summable H := (hf.comp_injective Subtype.val_injective).comp_injective d.injective
  have eq₁ : total (parity A) f = ∑' i, ∑' y, F (i,y) :=
    (e.tsum_eq (fun a : parity A => f a)).symm.trans sf.tsum_prod
  have eq₂ : total A f = ∑' i, ∑' y, H (i,y) :=
    (d.tsum_eq (fun a : A => f a)).symm.trans sh.tsum_prod
  rw [eq₁,eq₂,← tsum_mul_left,← tsum_mul_left,← tsum_mul_left]
  exact ⟨(sf.prod.mul_left l).tsum_le_tsum (fun i => (h i).1) (sh.prod.mul_left _),
    (sh.prod.mul_left _).tsum_le_tsum (fun i => (h i).2) (sf.prod.mul_left u)⟩

end CVP.ParityLift
