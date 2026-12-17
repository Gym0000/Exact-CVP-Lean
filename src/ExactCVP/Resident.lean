import ExactCVP.Stable
import ExactCVP.Hash
import ExactCVP.Gate
import ExactCVP.Emit

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace Pilot.R

def workText : Text := .seq B.hashCode (.seq Input.bothSort (B.countThen B.emitCode))
def coreSteps (u n k e : ℕ) :=
  (u+1)*(n+1)*(k+1)*22 +
    ((3+41*(u+1)+(3+41*(u+1))) + (11*(2^k+1)+3+29*(u+e+1)))

variable {u n k : ℕ}
namespace Input
variable (I : Input u n k)

theorem keyed_run (g : Good u k) {m : Memory} (loaded : I.Loaded m) :
    Runs I.win B.hashCode m ((u+1)*(n+1)*(k+1)*22) I.Writes I.Keyed := by
  obtain ⟨d,te,ta,tx⟩ := loaded
  have high := I.low_l
  have top := I.mid_le g
  have pw : (0:ℤ) ≤ ((2^k:ℕ):ℤ) := Int.natCast_nonneg _
  have hr : I.r = I.l+u := rfl
  have fh : I.h = I.r+u := rfl
  have hj : I.j = I.h+2^k+2^k+u := rfl
  have work := B.hash_run_desc (w := I.win) g.buckets d te ta tx I.low rfl rfl le_rfl rfl
    (show I.r+u ≤ I.win.hi by omega)
  apply work.mono _ le_rfl (fun _ _ h => h)
  intro a ha
  simp only [Writes,out,Finset.mem_union,mem_rg,mem_temps,Nat.add_sub_cancel] at ha ⊢
  omega

theorem count_subset : temps ∪ rg 214 2 ⊆ I.Writes := by
  intro a ha
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha))

theorem emit_run (g : Good u k) {m : Memory} (hd : I.Desc m)
    (left : B.SortedAt m I.h (2^k) I.f) (right : B.SortedAt m I.j (2^k) I.g)
    (ok : I.K ≤ I.Q) (total : m 214 = (I.K:ℤ)) (flag : m 215 = 1) :
    Runs I.win B.emitCode m (29*(u+I.K+1)) (temps ∪ rg I.out (2*I.K)) I.Answer := by
  obtain ⟨_,ru,_,rc,_,_,_,_,_,_,ph,pj,pout⟩ := hd
  have hi := I.address_fit g
  have low : 257 < I.out := by
    have hh := I.low_h
    unfold out j
    simp only [Nat.add_assoc]
    exact hh.trans_le (Nat.le_add_right ..)
  have em := B.emit_run (w := I.win) g.pos (by positivity) g.buckets left right
    ru rc ph pj pout I.low_h le_rfl (Nat.lt_succ_self _) (by omega)
  apply em.result
  intro z fr pairs
  refine ⟨(fr 213 (by simp only [Finset.mem_union,mem_rg,mem_temps]; omega)).trans pout,
    (fr 214 (by simp only [Finset.mem_union,mem_rg,mem_temps]; omega)).trans total, ?_, ?_⟩
  · rw [ite_eq_left ok]
    exact (fr 215 (by simp only [Finset.mem_union,mem_rg,mem_temps]; omega)).trans flag
  · rw [result,ite_eq_left ok]
    exact pairs

theorem guarded_run (g : Good u k) {m : Memory} (tables : I.Sorted m) :
    Runs I.win (B.countThen B.emitCode) m (11*(2^k+1)+3+29*(u+I.emitted+1))
      I.Writes I.Answer := by
  obtain ⟨hd,left,right⟩ := tables
  obtain ⟨_,_,_,rc,rq,_,_,_,_,_,ph,pj,pout⟩ := id hd
  have high := I.low_h
  have pp : (0:ℤ) ≤ ((2^k:ℕ):ℤ) := Int.natCast_nonneg _
  have endh : I.h+2^k+2^k+u = I.j := rfl
  have hin : 512+I.Q+2*u*u+I.j+2^k+2^k+u ≤ I.win.hi := by
    have := I.address_fit g
    unfold out at this
    omega
  by_cases ok : I.K ≤ I.Q
  · have path := B.countThen_success (body := B.emitCode) (bodyTicks := 29*(u+I.K+1))
      (bodyWrites := temps ∪ rg I.out (2*I.K)) (postBody := I.Answer)
      left.1 right.1 rc rq ph pj high le_rfl hin I.wide ok (by
        intro z fr hn hs
        apply I.emit_run g _ _ _ ok hn hs
        · apply I.desc_frame hd
          intro a ha hb
          exact fr a (by simp only [Finset.mem_union,mem_temps,mem_rg]; omega)
        · apply sortedKeep left
          intro a ha _
          exact fr a (by simp only [Finset.mem_union,mem_temps,mem_rg]; omega)
        · apply sortedKeep right
          intro a ha _
          exact fr a (by simp only [Finset.mem_union,mem_temps,mem_rg]; omega))
    rw [show I.emitted = I.K by exact ite_eq_left ok]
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
    refine ⟨(fr 213 (by simp)).trans pout, hn, ?_, ?_⟩
    · rw [ite_eq_right ok]; exact hs
    · rw [result, ite_eq_right ok]
      exact fun i => Fin.elim0 i

theorem resident (g : Good u k) {m : Memory} (h : I.Loaded m) :
    Runs I.win workText m (coreSteps u n k I.emitted) I.Writes I.Answer := by
  unfold workText coreSteps
  apply (I.keyed_run g h).seq_same
  intro y _ keys
  apply (I.bothSort_run g keys).seq_same
  exact fun _ _ tables => I.guarded_run g tables

theorem resident_bound (g : Good u k) :
    coreSteps u n k I.emitted ≤ 200 * volume u n k I.q.length I.emitted := by
  have h := g.buckets
  unfold coreSteps volume
  ring_nf
  omega
end Input

theorem work_clean : coinFree (lowered workText) = true := by rfl
#print axioms workText
#print axioms Input.resident
end Pilot.R
