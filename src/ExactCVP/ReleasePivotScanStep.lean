import ExactCVP.ReleasePivotScanBlocks

/-!
# The scan invariant across both conditional branches
-/

namespace CVPRelease.Pivot.Scan

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open LinftySVP.Layered.Main.Impl.ReduceBasis (addressWidth)
open LinftySVP.Layered.Main.Impl.ReduceBasis.Completion (Layout)
open RSA.RAM.Lib RSA.RAM.Lib.Compose

variable {w : Window} {n p : ℕ} {z : Fin n → ℤ} {l : Layout w (active z)}
    {m u : LinftySVP.Algorithm.Memory}

private theorem select_emit {E : Finset ℕ} (ctrl : ctl ∈ E) (reg : ctl < w.hi)
    (w₁ : LinftySVP.Algorithm.bits (m 55) ≤ (w.env 0).width)
    (w₂ : LinftySVP.Algorithm.bits (m 59) ≤ (w.env 0).width)
    (on : 0 < m 55 ∨ 0 < m 59) (h : Build.Trace w E (block emit) m u 3) :
    ∃ v k, Build.Trace w E select m v k ∧ k ≤ 7 ∧ SameOutside {ctl} u v := by
  by_cases first : 0 < m 55
  · exact ⟨_,_,Build.Trace.ifPos (r := 55) first reg w₁ h,by decide,SameOutside.refl _ _⟩
  · have second := on.resolve_left first
    exact ⟨_,_,Build.Trace.ifNonpos (r := 55) first reg w₁ ctrl
      (Build.Trace.ifPos (r := 59) second reg w₂ h),by decide,
      (SameOutside.refl _ _).update (by simp) 1⟩

private theorem select_skip (reg : ctl < w.hi)
    (w₁ : LinftySVP.Algorithm.bits (m 55) ≤ (w.env 0).width)
    (w₂ : LinftySVP.Algorithm.bits (m 59) ≤ (w.env 0).width)
    (off : ¬(0 < m 55 ∨ 0 < m 59)) :
    ∃ v k, Build.Trace w {ctl} select m v k ∧ k ≤ 7 := by
  obtain ⟨h₁,h₂⟩ := not_or.mp off
  exact ⟨_,_,Build.Trace.ifNonpos (r := 55) h₁ reg w₁ (by simp)
    (Build.Trace.ifNonpos (r := 59) h₂ reg w₂ (by simp) (Build.Trace.skip _ _ _)),by decide⟩

theorem body_run (i : Fin n) (h : Cursor l p (i.val+1) m)
    (small : LinftySVP.Algorithm.bits (z i) ≤ (w.env 0).width)
    (square : LinftySVP.Algorithm.bits (z i * z i) ≤ (w.env 0).width) :
    Runs w body m 11 (area l.vec (active z)) (Cursor l p i.val) := by
  let r := active z - (i.val+1)
  let t := evalBlock probe m
  obtain ⟨probePath,count,val,test⟩ := probe_trace i h small
  have above := l.above
  have probeSub : ({54,57,58,59} : Finset ℕ) ⊆ area l.vec (active z) := by
    intro j hj
    simp [area] at hj ⊢
    omega
  have used : t 55 = r := (probePath.frame 55 (by decide)).trans h.used
  have one : t 56 = 1 := (probePath.frame 56 (by decide)).trans h.one
  have base : t 51 = l.vec := (probePath.frame 51 (by decide)).trans h.loaded.vec
  have w₁ : LinftySVP.Algorithm.bits (t 55) ≤ (w.env 0).width := by
    rw [used]
    exact addressWidth (((Nat.sub_le _ _).trans (active_le z)).trans h.loaded.room)
  have w₂ : LinftySVP.Algorithm.bits (t 59) ≤ (w.env 0).width := test ▸ square
  have testEq : (0 < t 55 ∨ 0 < t 59) ↔ i.val < active z := by
    rw [used, test]
    exact select_iff i
  have reg := bank_room l
  by_cases hi : i.val < active z
  · have cap : l.vec+r < w.hi := by
      have := l.separate
      have := l.room
      omega
    obtain ⟨emitPath,inc,out⟩ := emit_trace base used one val above cap small
    have emitSub : ({55,57,l.vec+r} : Finset ℕ) ⊆ area l.vec (active z) := by
      intro j hj
      simp [area] at hj ⊢
      omega
    obtain ⟨v,k,sel,charge,ctrl⟩ := select_emit (by simp [area]) reg w₁ w₂
      (testEq.mpr hi) (emitPath.mono emitSub)
    have path := (probePath.mono probeSub).seq sel
    have keep (j : ℕ) (ne : j ≠ ctl) (out : j ∉ ({55,57,l.vec+r} : Finset ℕ)) :
        v j = t j := (ctrl _ (by simp [ne])).trans (emitPath.frame _ out)
    refine ⟨v,_,path.steps,by omega,⟨h.loaded.keep path.frame,?_,?_,?_,?_⟩,path.frame,path.writes⟩
    · exact (keep 54 (by decide) (by simp; omega)).trans count
    · rw [ctrl 55 (by decide), inc]
      omega
    · exact (keep 56 (by decide) (by simp; omega)).trans one
    · intro j hj
      rcases Nat.lt_or_eq_of_le (show j.val ≤ r by omega) with lt | eq
      · exact (keep _ (by change _ ≠ 256; omega) (by simp; omega)).trans
          ((probePath.frame _ (by simp; omega)).trans (h.written j lt))
      · rw [ctrl _ (by simp [show ctl = 256 from rfl]; omega),
          input_at_offset i hi j eq]
        exact (congrArg (fun x => evalBlock emit t (l.vec+x)) eq).trans out
  · obtain ⟨v,k,sel,charge⟩ := select_skip reg w₁ w₂ (mt testEq.mp hi)
    have path := (probePath.mono probeSub).seq (sel.mono (by simp [area]))
    refine ⟨v,_,path.steps,by omega,⟨h.loaded.keep path.frame,?_,?_,?_,?_⟩,path.frame,path.writes⟩
    · exact (sel.frame 54 (by decide)).trans count
    · rw [sel.frame 55 (by decide), used]
      omega
    · exact (sel.frame 56 (by decide)).trans one
    · intro j hj
      omega

#print axioms body_run

end CVPRelease.Pivot.Scan
