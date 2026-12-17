import ExactCVP.ReleaseWeightJoinPackStep

/-! # Descending packing pass with no initialization of the destination -/

namespace CVPRelease.WeightJoin

open LinftySVP.Algorithm (Memory bits addressBits State Program Instr run instructionCost space init)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open WeighAll (Fraction)
open Spec (Basis Coeff)

variable {W : Window} {s u : Memory} {o N j : ℕ} {D : ℤ} {v : Fin N → Fraction}

theorem pair_sub (hj : j < N) :
    pairWrites (pairs o N+2*j) ⊆ loopWrites o N := by
  intro x hx
  simp only [pairWrites, Finset.mem_insert, Finset.mem_singleton] at hx
  rw [mem_loopWrites, weights]
  omega

theorem packed_step (a : Area W o N) (hj : j < N) (prev : Packed o v (j+1) s)
    (fr : SameOutside (locateWrites ∪ pairWrites (pairs o N+2*j)) s u)
    (num : u (pairs o N+2*j) = (v ⟨j,hj⟩).num)
    (den : u (pairs o N+2*j+1) = ((v ⟨j,hj⟩).den : ℤ)) :
    Packed o v j u := by
  have high : 258 ≤ pairs o N := a.high.trans (Nat.le_add_right ..)
  intro i hi
  by_cases eq : i.val = j
  · rw [show i = ⟨j,hj⟩ from Fin.ext eq]
    exact ⟨num, den⟩
  have old := prev i (by omega)
  refine ⟨(fr _ ?_).trans old.1, (fr _ ?_).trans old.2⟩
  all_goals
    simp only [Finset.mem_union, locateWrites, mem_rg, pairWrites, Finset.mem_insert,
      Finset.mem_singleton]
    omega

theorem pack_round (a : Area W o N) (hj : j < N) (inv : Packing o D v (j+1) s)
    (same : ((v ⟨j,hj⟩).den : ℤ) = D*D)
    (wide : WeighAll.fieldBits (v ⟨j,hj⟩) ≤ (W.env 0).width) :
    Runs W (.seq locate transferPair) s (5+3) (loopWrites o N) (Packing o D v j) := by
  have high := a.high
  have top := a.fit
  let i : Fin N := ⟨j,hj⟩
  let p := pairs o N+2*j
  have lo : 258 ≤ p := by unfold p pairs; omega
  have hi : p+1 < W.hi := by unfold p pairs; omega
  have sub : locateWrites ∪ pairWrites p ⊆ loopWrites o N :=
    Finset.union_subset ((Finset.subset_union_right).trans Finset.subset_union_left) (pair_sub hj)
  have pass : Runs W (.seq locate transferPair) s (5+3) (locateWrites ∪ pairWrites p)
      (fun z => z 30 = (j : ℤ) ∧ z p = (v i).num ∧ z (p+1) = ((v i).den : ℤ)) := by
    apply (locate_run a hj inv.src inv.dst inv.one inv.left).seq
    intro t f loc
    have read : t (o+j) = (v i).num :=
      (f _ (by simp only [locateWrites, mem_rg]; omega)).trans (inv.raw i)
    have square : t 26 = ((v i).den : ℤ) :=
      (f _ (by simp [locateWrites])).trans (inv.square.trans same.symm)
    obtain ⟨wn, wd⟩ := WeighAll.fieldBits_le.mp wide
    apply (transfer_run a.room lo hi (by omega : o+j < W.hi) loc.src loc.num loc.den
      read square wn wd).result
    intro z g result
    exact ⟨(g 30 (by simp only [pairWrites, Finset.mem_insert, Finset.mem_singleton]; omega)).trans
      loc.left, result⟩
  apply pass.mono sub le_rfl
  rintro z fr ⟨left, num, den⟩
  exact inv.advance a (fr.mono sub) left (packed_step a hj inv.done fr num den)

theorem pack_loop_run (a : Area W o N) (start : Packing o D v N s)
    (same : ∀ i, ((v i).den : ℤ) = D*D)
    (wide : ∀ i, WeighAll.fieldBits (v i) ≤ (W.env 0).width) :
    Runs W packLoop s (N*((5+3)+3)+3) (loopWrites o N) (Packing o D v 0) := by
  have ctrl : ctl ∈ loopWrites o N := mem_loopWrites.mpr (.inr (.inl rfl))
  exact Runs.countdown (I := Packing o D v) a.room ctrl a.layout.toSegment.count start
    (fun _ _ h => h.left) (fun _ _ h => h.control a)
    (fun _ _ hj inv => pack_round a hj inv (same _) (wide _))

#print axioms pair_sub
#print axioms packed_step
#print axioms pack_round
#print axioms pack_loop_run
end CVPRelease.WeightJoin
