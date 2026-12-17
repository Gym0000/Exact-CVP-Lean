import ExactCVP.ReleaseListRise
import ExactCVP.ReleaseRelocForest

/-! # Resolve every absolute jump of the one installed reverse-traversal body -/
namespace CVPRelease.ListInvoke

theorem positioned : AuxRequest.Positioned := by
  intro pc
  have old : AuxSeal.program 0 = RelocForest.origin (AuxEntry.program 0) := by
    rw [RelocForest.origin_eq (AuxEntry.length 0),AuxSeal.program,AuxSeal.prelude,
      List.append_assoc,List.append_assoc]
  rw [old]
  have same := RelocForest.text_body_map AuxEntry.size pc
  rw [AuxSeal.program,AuxSeal.prelude,List.append_assoc,List.append_assoc]
  exact same.symm

#print axioms positioned
end CVPRelease.ListInvoke

