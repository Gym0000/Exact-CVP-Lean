import ExactCVP.ReleaseFlexBucketStable

/-! # Exact count, inclusive cutoff, and physical emission by the pilot worker -/

namespace CVPRelease.FlexBucket.Batch

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Pilot Pilot.R

variable {u n k : ℕ} (I : Batch u n k) {m : Memory}

theorem count_subset : temps ∪ rg 214 2 ⊆ I.Writes := by
  intro a ha
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha))

theorem emit_run (good : Good u k) (hp : 258 ≤ I.p) (hd : I.Desc m)
    (left : B.SortedAt m I.h (2^k) I.f) (right : B.SortedAt m I.j (2^k) I.g)
    (ok : I.K ≤ I.Q) (total : m 214 = (I.K:ℤ)) (flag : m 215 = 1) :
    Runs I.win B.emitCode m (29*(u+I.K+1)) (temps ∪ rg I.out (2*I.K)) I.Answer := by
  obtain ⟨_,ru,_,rc,_,_,_,_,_,_,ph,pj,pout⟩ := hd
  have hi := I.address_fit good
  have low : 257 < I.out := by have := I.low_l hp; have := I.out_eq; omega
  have em := B.emit_run (w := I.win) good.pos (by positivity) good.buckets left right
    ru rc ph pj pout (I.low_h hp) le_rfl (Nat.lt_succ_self _) (by omega)
  apply em.result
  intro z fr pairs
  have keep (d : ℕ) (lo : 213 ≤ d) (hi : d ≤ 215) : z d = m d :=
    fr d (by simp only [Finset.mem_union, mem_rg, mem_temps]; omega)
  rw [Answer, result, ite_eq_left ok, ite_eq_left ok]
  exact ⟨(keep 213 le_rfl (by decide)).trans pout, (keep 214 (by decide) (by decide)).trans total,
    (keep 215 (by decide) le_rfl).trans flag, pairs⟩

theorem guarded_run (good : Good u k) (hp : 258 ≤ I.p) (tables : I.Sorted m) :
    Runs I.win (B.countThen B.emitCode) m (11*(2^k+1)+3+29*(u+I.emitted+1))
      I.Writes I.Answer := by
  obtain ⟨hd,left,right⟩ := tables
  obtain ⟨_,_,_,rc,rq,_,_,_,_,_,ph,pj,pout⟩ := id hd
  have high := I.low_h hp
  have pow0 : (0:ℤ) ≤ ((2^k:ℕ):ℤ) := Int.natCast_nonneg _
  have endh : I.h+2^k+2^k+u = I.j := rfl
  have hin : 512+I.Q+2*u*u+I.j+2^k+2^k+u ≤ I.win.hi := by
    have := I.address_fit good
    unfold out at this
    omega
  by_cases ok : I.K ≤ I.Q
  · have path := B.countThen_success (body := B.emitCode) (bodyTicks := 29*(u+I.K+1))
      (bodyWrites := temps ∪ rg I.out (2*I.K)) (postBody := I.Answer)
      left.1 right.1 rc rq ph pj high le_rfl hin I.wide ok (by
        intro z fr hn hs
        apply I.emit_run good hp _ _ _ ok hn hs
        · apply I.desc_frame hd
          intro a ha hb
          exact fr a (by simp only [Finset.mem_union, mem_temps, mem_rg]; omega)
        · apply sortedKeep left
          intro a ha _
          exact fr a (by simp only [Finset.mem_union, mem_temps, mem_rg]; omega)
        · apply sortedKeep right
          intro a ha _
          exact fr a (by simp only [Finset.mem_union, mem_temps, mem_rg]; omega))
    rw [show I.emitted = I.K from ite_eq_left ok]
    apply path.mono _ (by omega) (fun _ _ h => h)
    apply Finset.union_subset I.count_subset
    apply Finset.union_subset
    · exact Finset.Subset.trans Finset.subset_union_left I.count_subset
    · rw [show I.K = I.emitted from (ite_eq_left ok).symm]
      exact Finset.subset_union_right
  · have path := B.countThen_failure left.1 right.1 rc rq ph pj high le_rfl hin I.wide
      B.emitCode (Nat.lt_of_not_ge ok)
    apply path.mono I.count_subset (by omega)
    rintro z fr ⟨hn,hs⟩
    rw [Answer, result, ite_eq_right ok, ite_eq_right ok]
    exact ⟨(fr 213 (by simp)).trans pout, hn, hs, fun i => Fin.elim0 i⟩

/-- This is the literal pilot text with its original instruction budget. -/
theorem resident (good : Good u k) (hp : 258 ≤ I.p) (d : I.Loaded m) :
    Runs I.win R.workText m (R.coreSteps u n k I.emitted) I.Writes I.Answer := by
  unfold workText coreSteps
  apply (I.keyed_run good hp d).seq_same
  intro y _ keys
  apply (I.bothSort_run good hp keys).seq_same
  exact fun _ _ tables => I.guarded_run good hp tables

theorem work_size : (lowered R.workText).size = 258 := rfl
#print axioms R.workText
#print axioms emit_run
#print axioms guarded_run
#print axioms resident

end CVPRelease.FlexBucket.Batch
