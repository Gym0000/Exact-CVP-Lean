import LinftySVP.Layered.Impl.ReduceBasis.Traversal

/-! Bounded descent through an array. The body is responsible for physically
decrementing the counter and reestablishing the memory invariant. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis
open Algorithm Structured Kit

theorem countDown {w : Window} {body : Text} {counter : Fin 256} {D : Finset ℕ}
    (I : ℕ → Memory → Prop) (cost : ℕ) (reg : ctl < w.hi) (control : ctl ∈ D)
    (guard : ∀ {n m}, I n m → m counter.val = n)
    (width : ∀ {n m}, I n m → bits (m counter.val) ≤ (w.env 0).width)
    (stable : ∀ {n m}, I n m → I n (m.update ctl 1))
    (bodyRun : ∀ {n m}, I (n+1) m → ∃ v k, Steps w body m v k ∧
      k ≤ cost ∧ SameOutside D m v ∧ I n v)
    {n m} (entry : I n m) :
    ∃ u k, Steps w (.whilePos counter body) m u k ∧ k ≤ (cost+3)*n+3 ∧
      SameOutside D m u ∧ I 0 u := by
  induction n generalizing m with
  | zero =>
    exact ⟨_,_,Steps.whileDone (by (rw [guard entry]; decide)) reg (width entry),by simp,
      (SameOutside.refl _ _).update control 1,stable entry⟩
  | succ n ih =>
    obtain ⟨v,i,step,charge,writes,bodyPost⟩ := bodyRun entry
    obtain ⟨u,j,rest,left,keep,doneInv⟩ := ih (stable bodyPost)
    have on : 0 < m counter.val := by rw [guard entry]; positivity
    exact ⟨u,_,Steps.whileMore on reg (width entry) step rest,by rw [Nat.mul_succ]; omega,
      (writes.update control 1).trans keep,doneInv⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis
