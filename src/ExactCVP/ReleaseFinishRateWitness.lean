import ExactCVP.ReleaseFinishRateAggregate

/-!
# Realizability at any PC

This constructs witnesses to the entry hypotheses. Input packing is
external to the 683 instructions and has no role in their timing proof.
-/
namespace CVPRelease.FinishRate

open LinftySVP.Algorithm (Memory Program State run)
open CVPBase.Distance (denominator)
open Spec (Basis Coeff)

variable {m n first : ℕ} {q : ℤ}

def dense (first : ℕ) (A : Basis m n) (t : Fin m → ℚ) (us raw : List (Coeff n))
    (a d : ℕ) (r : ℚ) (b q : ℤ) (pc : ℕ) : Call :=
  ⟨m,n,CorrSpace.dense first (CleanList.cap A d r) m n us.length raw.length,A,t,us,raw,
    a,d,b,q,pc⟩

theorem exists_ready (high : 258 ≤ first) (A : Basis m n) (t : Fin m → ℚ)
    (us raw : List (Coeff n)) (a d : ℕ) (r : ℚ) (b : ℤ) (pos : 0 < q)
    (pc clock peak : ℕ) (old : Memory) :
    let c := dense first A t us raw a d r b q pc
    ∃ s : State, s.pc = pc ∧ s.time = clock ∧ s.peak = peak ∧ Ready c r s ∧
      ∀ i ≥ c.p.free, s.mem i = old i := by
  intro c
  let v := ((((old.update 130 a).update 131 d).update 132 (denominator A t)).update
    133 b).update 134 q
  obtain ⟨u,entry,fr⟩ := CorrSpace.exists_entry high (CleanList.cap A d r) A t us raw v
  have regs (i : ℕ) (lo : 130 ≤ i) (hi : i ≤ 134) : u i = v i :=
    fr _ (.inr lo) (.inl (by omega))
  have ht : 258 ≤ c.p.target := high.trans (Nat.le_add_right ..)
  refine ⟨⟨pc,u,false,clock,peak⟩,rfl,rfl,rfl,
    ⟨entry,high,ht,rfl,?_,?_,?_,?_,?_,pos,rfl,rfl⟩,?_⟩
  · exact (regs 130 (by decide) (by decide)).trans (by simp [v,Finsupp.update_apply,c,dense])
  · exact (regs 131 (by decide) (by decide)).trans (by simp [v,Finsupp.update_apply,c,dense])
  · exact (regs 132 (by decide) (by decide)).trans (by simp [v,Finsupp.update_apply,c,dense])
  · exact (regs 133 (by decide) (by decide)).trans (by simp [v,Finsupp.update_apply,c,dense])
  · exact (regs 134 (by decide) (by decide)).trans (by simp [v,c,dense])
  · intro i hi
    have low : 258 ≤ i := entry.bounds.high.trans hi
    refine (fr i (.inr (by omega)) (.inr hi)).trans ?_
    simp only [v,Finsupp.update_apply]
    split_ifs <;> first | rfl | omega

/-- All input sizes are permitted. Arbitrary host code can precede
and follow the linked program, with arbitrary old time and peak. -/
theorem relocated (high : 258 ≤ first) (A : Basis m n) (t : Fin m → ℚ)
    (us raw : List (Coeff n)) (a d : ℕ) (r : ℚ) (b : ℤ) (pos : 0 < q)
    (pre post : Program) (clock peak : ℕ) (old : Memory) :
    let c := dense first A t us raw a d r b q pre.length
    let H := pre ++ ListReturn.program pre.length ++ post
    ∃ s z k, s.pc = pre.length ∧ s.time = clock ∧ s.peak = peak ∧ Ready c r s ∧
      (∀ i ≥ c.p.free, s.mem i = old i) ∧
      Placed c r H s z k (cost c.p A t us raw a d b q pre.length) ∧
      ∀ i ≥ c.endAt, z.mem i = old i := by
  intro c H
  obtain ⟨s,pc,time,start,h,dirty⟩ := exists_ready high A t us raw a d r b pos pre.length
    clock peak old
  have loc : Guest.Placed H s.pc (ListReturn.program s.pc) := by
    rw [pc]
    exact PublicCopy.placed_append pre post ListReturn.program
  obtain ⟨z,k,cert⟩ := placed h loc
  refine ⟨s,z,k,pc,time,start,h,dirty,cert,fun i hi => (cert.tail i hi).trans (dirty _ ?_)⟩
  exact (show c.p.free ≤ c.endAt by rw [c.end_eq]; exact Nat.le_add_right ..).trans hi

#print axioms dense
#print axioms exists_ready
#print axioms relocated

end CVPRelease.FinishRate
