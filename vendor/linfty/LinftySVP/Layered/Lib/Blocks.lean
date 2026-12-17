module

public import LinftySVP.Layered.Alloc
public import LinftySVP.Layered.Lib.Regs

@[expose] public section


/-! Sequential rules for named blocks and allocation instructions. -/

noncomputable section
namespace LinftySVP.Layered
open Algorithm Structured Constructors.Resources

theorem sep_pure (P : HProp) (φ : Prop) : P ∗ ⌜φ⌝ = fun h => φ ∧ P h := by
  funext h
  apply propext
  constructor
  · rintro ⟨l,r,hl,⟨hp,hr⟩,_,rfl⟩
    change r = (fun _ => none) at hr
    subst r
    exact ⟨hp,by simpa using hl⟩
  · rintro ⟨hp,hs⟩
    exact ⟨h,fun _ => none,hs,⟨hp,rfl⟩,fun _ => Or.inr rfl,by simp⟩

theorem pool_parts (b lo hi : ℕ) :
    Pool b lo hi = fun h => lo ≤ hi ∧ ((b ↦ₕ (lo : ℤ)) ∗ Junk lo (hi-lo)) h := by
  rw [Pool,← sep_assoc,sep_pure]

namespace Alloc

end Alloc

namespace BlockAction
end BlockAction

end LinftySVP.Layered
