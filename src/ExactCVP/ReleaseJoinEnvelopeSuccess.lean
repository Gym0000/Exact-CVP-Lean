import ExactCVP.ReleaseJoinEnvelopeBoundary

/-! # Adjacent decisions at the quota and a signed placement with dirty memory -/

namespace CVPRelease.JoinEnvelope.Boundary

open LinftySVP.Algorithm (State run)
open GroupGate (Data)
open GroupGate.Test (emptyDim empty_input host embedded start cap_zero singleton_total zeroDraw
  one_run signedStart signed_input signed_pass signed_words exampleDraw)

theorem at_limit (s : State) :
    let D := emptyDim 1 510
    let a := zeroDraw D
    ∃ z k, Exit D host (start D s) (allowance 1 510) a z k ∧
      z.mem 254 = 1 ∧ z.mem 255 = 0 ∧ z.mem 251 = 0 ∧
      D.next a = 275 ∧ z.mem 249 = 275 ∧
      (Guest.Clean 258 s.mem → Guest.Clean 275 z.mem) := by
  intro D a
  obtain ⟨z,k,x⟩ := (empty_contract s (by decide : 0 < 1) 510).realize a
  have edge : D.total a = D.Q := (singleton_total 510).trans (cap_zero D).symm
  obtain ⟨yes,bal,_⟩ := x.output.at_limit edge
  have next : D.next a = 275 := by
    rw [Data.next,ite_eq_left edge.le,Data.plan,GroupBuild.plan_end,GroupBuild.space]
    change D.base + 2*D.e a + _ = 275
    rw [show D.base = 267 from (by decide : BucketDraw.out 1 0 258 = 267),
      D.size a edge.le,show D.K a = 1 from rfl,Nat.mul_zero D.v]
  refine ⟨z,k,x,(x.output.required yes).1,yes,bal,next,
    (x.success yes).1.trans (congrArg Nat.cast next),?_⟩
  intro clean
  rw [← next]
  exact x.clean fun j hj => (GroupGate.Test.install_high D s.mem j
    ((show 256 < 258 by decide).trans_le hj)).trans (clean j hj)

theorem one_more (s : State) :
    let D := emptyDim 1 511
    let a := zeroDraw D
    ∃ z k, Exit D host (start D s) (allowance 1 511) a z k ∧
      z.mem 254 = 1 ∧ z.mem 255 = 1 ∧ z.mem 251 = -1 ∧
      D.next a = 269 ∧ z.mem 249 = s.mem 249 ∧
      ∀ j ≥ 269, z.mem j = s.mem j := by
  intro D a
  obtain ⟨z,k,x⟩ := (empty_contract s (by decide : 0 < 1) 511).realize a
  have total : D.total a = 513 := singleton_total 511
  have excess : D.Q < D.total a := by rw [total,cap_zero]; decide
  have bad := x.failed.mpr excess
  have ok : D.K a ≤ D.Q := by rw [cap_zero]; exact show 1 ≤ 512 by decide
  have next : D.next a = 269 := by
    rw [Data.next,ite_eq_right (not_le.mpr excess)]
    change D.base + 2*D.e a = 269
    rw [show D.base = 267 from (by decide : BucketDraw.out 1 0 258 = 267),
      show D.e a = 1 from ite_eq_left ok]
  refine ⟨z,k,x,x.output.emit.trans (ite_eq_left ok),bad,?_,next,
    (x.stale bad).trans (by simp [start,GroupGate.Test.install,Finsupp.update_apply]),?_⟩
  · rw [x.output.balance,total,cap_zero]; rfl
  · intro j hj
    exact (x.above j (next.symm ▸ hj)).trans (GroupGate.Test.install_high D _ j (by omega))

abbrev fixture := GroupGate.Test.signed

theorem signed_data : Incoming fixture 3 := by
  apply incoming_of_entries
  · intro x hx j
    have eq : x = ![-5] := List.mem_singleton.mp hx
    rw [eq]; fin_cases j; decide
  · intro x hx j
    have eq : x = ![2] := List.mem_singleton.mp hx
    rw [eq]; fin_cases j; decide
  · intro j; fin_cases j; decide
  · intro i j; fin_cases i; fin_cases j; decide
  · intro i; fin_cases i; decide
  · intro i; fin_cases i; decide

/-- The negative input -5 forces both true maxima to be three even in
the presence of arbitrarily wide unrelated caller words. -/
theorem signed_widths (s : State) :
    fixture.width (signedStart s).mem = 3 ∧ ParityRows.magnitudeWidth fixture.xs.get = 3 := by
  have input := (signed_input s).1
  have upper := widths input signed_data
  let i : Fin fixture.u := ⟨0,by decide⟩
  have h : (fixture.xs.get i 0).natAbs.size = 3 := by
    unfold i
    decide
  have lo : (fixture.xs.get i 0).natAbs.size ≤ fixture.width (signedStart s).mem :=
    input.resident.bounds.rows i 0
  have lo' : (fixture.xs.get i 0).natAbs.size ≤ ParityRows.magnitudeWidth fixture.xs.get :=
    ParityRows.fits fixture.xs.get i 0
  exact ⟨le_antisymm upper.1 (h ▸ lo),le_antisymm upper.2 (h ▸ lo')⟩

/-- This call actually returns to 787 with word 249 pointing to 288.
The original negative coefficient and all the caller's words beyond
the allocation survive. The free tail need not have been clean. -/
theorem signed_success (s : State) :
    ∃ z k, run host k (signedStart s) = PMF.pure z ∧
      Exit fixture host (signedStart s) (fixture.factor * unitCost 10) exampleDraw z k ∧
      z.pc = 787 ∧ z.mem 255 = 0 ∧ z.mem 249 = 288 ∧ fixture.next exampleDraw = 288 ∧
      z.mem 261 = -5 ∧ z.mem 279 = -24 ∧
      (∀ j ≥ 288, z.mem j = s.mem j) ∧ (Guest.Clean 264 s.mem → Guest.Clean 288 z.mem) := by
  have input := (signed_input s).1
  have d : Sizes fixture host.length 10 :=
    ⟨by decide,by decide,by decide,by decide,by decide,host_bits,incoming_mono signed_data (by decide)⟩
  obtain ⟨z,k,det,o⟩ := one_run input rfl rfl embedded exampleDraw
  have x := exit_of_outcome input (estimate input d) o
  obtain ⟨pass,_,_,_,_,word,mid,_⟩ := signed_words o.output
  have next : fixture.next exampleDraw = 288 := by
    exact_mod_cast ((x.success pass).1.symm.trans word)
  have saved (j) (hj : 288 ≤ j) : z.mem j = s.mem j := by
    rw [x.above j (next.symm ▸ hj)]
    change GroupGate.Test.install fixture (GroupGate.Test.payload s.mem) j = _
    rw [GroupGate.Test.install_high _ _ _ (by omega)]
    have ne (p : ℕ) (hp : p ≤ 263) : j ≠ p := by omega
    simp [GroupGate.Test.payload,Finsupp.update_apply,ne]
  refine ⟨z,k,det,x,x.pc,pass,word,next,?_,mid,saved,
    fun clean j hj => (saved j hj).trans (clean j (by omega))⟩
  exact x.frame.resident.rows ⟨0,by decide⟩ 0

end CVPRelease.JoinEnvelope.Boundary
