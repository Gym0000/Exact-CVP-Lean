module

public import CVP.LiftFibers
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform mass bounds through a chain of binary quotients -/

@[expose] public section
noncomputable section
namespace CVP.ParityLift

variable {G : Type*} [AddCommGroup G] {A K : AddSubgroup G}

def sectionMap (h : K ≤ A) (p : Cosets A K × K) : A :=
  ⟨(representative A K p.1:G) + p.2,
    A.add_mem (representative A K p.1).property (h p.2.property)⟩

theorem section_bijective (h : K ≤ A) : Function.Bijective (sectionMap h) := by
  constructor
  · rintro ⟨i,y⟩ ⟨j,z⟩ he
    have eq : (representative A K i:G) + y = representative A K j + (z:G) :=
      congrArg Subtype.val he
    have sub : (representative A K i:G) - representative A K j = (z:G) - y :=
      sub_eq_sub_iff_add_eq_add.mpr (eq.trans (add_comm ..))
    have e := unique A K i j (sub ▸ K.sub_mem z.property y.property)
    subst j
    exact Prod.ext rfl (Subtype.ext (add_left_cancel eq))
  · intro x
    obtain ⟨i,hi⟩ := cover A K x
    refine ⟨(i,⟨_,hi⟩), Subtype.ext ?_⟩
    change (representative A K i:G) + ((x:G) - representative A K i) = (x:G)
    abel

theorem coarsen (h : K ≤ A) (hk : 0 < K.index) {f : G → ℝ}
    (hf : Summable f) {l u : ℝ}
    (b : ∀ x, Bounds K (fun z => f (x+z)) l u) : Bounds A f l u := by
  have idx : Nat.card (Cosets A K) * A.index = K.index :=
    AddSubgroup.relIndex_mul_index h
  have card : 0 < Nat.card (Cosets A K) := Nat.pos_of_ne_zero fun e => by
    rw [e,zero_mul] at idx
    exact hk.ne idx
  let _ : Finite (Cosets A K) := (Nat.card_pos_iff.mp card).2
  let _ : Fintype (Cosets A K) := Fintype.ofFinite _
  let e := Equiv.ofBijective _ (section_bijective h)
  let g := fun i : Cosets A K => total K (fun z => f ((representative A K i:G)+z))
  have sm : Summable (fun p => f (e p:G)) :=
    (hf.comp_injective Subtype.val_injective).comp_injective e.injective
  have sum : total A f = ∑ i, g i := by
    refine ((e.tsum_eq (fun a : A => f a)).symm.trans sm.tsum_prod).trans ?_
    rw [tsum_fintype]
    rfl
  have step (i : Cosets A K) : l * (∑' x, f x) ≤ K.index * g i ∧
      (K.index:ℝ) * g i ≤ u * ∑' x, f x := by
    have t := b (representative A K i)
    have eq : (∑' z, f ((representative A K i:G)+z)) = ∑' z, f z :=
      (Equiv.addLeft (representative A K i:G)).tsum_eq f
    unfold Bounds at t
    rw [eq] at t
    exact t
  have lo := Finset.sum_le_sum (s := Finset.univ) fun i _ => (step i).1
  have hi := Finset.sum_le_sum (s := Finset.univ) fun i _ => (step i).2
  rw [Nat.card_eq_fintype_card] at idx
  have pos : (0:ℝ) < Fintype.card (Cosets A K) := by exact_mod_cast Fintype.card_pos
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,← sum,
    ← idx,Nat.cast_mul,mul_assoc] at lo hi
  exact ⟨(mul_le_mul_iff_right₀ pos).mp lo,(mul_le_mul_iff_right₀ pos).mp hi⟩

theorem combine (hd : Function.Injective (twice G)) {f : G → ℝ} (hf : Summable f)
    {l u l' u' : ℝ} (hl : 0 ≤ l') (hu : 0 ≤ u')
    (a : Bounds (parity A) f l u)
    (rest : ∀ i : Digits A, Bounds (half A) (fun y => f (tag A i + (y+y))) l' u') :
    Bounds A f (l'*l) (u'*u) := by
  obtain ⟨lo,hi⟩ := step A hd hf rest
  have l₁ := mul_le_mul_of_nonneg_left a.1 hl
  have l₂ := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) (parity A).index)
  have u₁ := mul_le_mul_of_nonneg_left a.2 hu
  have u₂ := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) (parity A).index)
  unfold Bounds
  rw [index_identity A, Nat.cast_mul]
  constructor
  · linarith only [l₁,l₂]
  · linarith only [u₁,u₂]

end CVP.ParityLift
