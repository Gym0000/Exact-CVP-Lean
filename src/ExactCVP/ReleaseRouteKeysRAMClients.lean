import ExactCVP.ReleaseRouteKeysRAMTests
import ExactCVP.ReleaseRouteKeysRAMVisits

/-!
# Closed checks of the handoff to the two chronological passes

In each case IDs 0 and 1 have the same physical key and opposite sides.
ID 2 sorts before that pair, so a sorted-position index in the side
column would change the output.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, bits → mag, addressBits → addrBits

namespace CVPRelease.RouteKeysRAM

namespace Tests

def bases : Middle.Bases := ⟨580,540,600,620⟩

private theorem ids (j : ℕ) :
    Stream (signed j) 560 bases.home (List.finRange (signed j).u) (image (signed j)) := by
  refine ⟨?_,?_,List.Perm.refl _,?_⟩
  · rw [image_low _ _ (by decide)]; rfl
  · rw [image_low _ _ (by decide)]; rfl
  · change WordsAt (image (signed j)) 560 [0,1,2]
    simp only [wordsAt_cons,wordsAt_nil,and_true]
    simp only [image,Finsupp.onFinset_apply,contents,ite_eq_left (by decide : 560 < 675),
      ite_eq_left (by decide : 256 < 560),ite_eq_left (by decide : 561 < 675),
      ite_eq_left (by decide : 256 < 561),ite_eq_left (by decide : 562 < 675),
      ite_eq_left (by decide : 256 < 562), Nat.reduceAdd]
    change data (signed 0) 560 = 0 ∧ data (signed 0) 561 = 1 ∧ data (signed 0) 562 = 2
    decide

private theorem middleSpace :
    Middle.CallerSpace (window (signed 1)) bases (signed 1).keys 560 (signed 1).u := by
  constructor
  · constructor <;> simp [window,bases,signed,exampleTable,apart]
  all_goals simp [window,bases,signed,exampleTable,apart]

private theorem rootSpace :
    RootPass.CallerSpace (window (signed 0)) bases (signed 0).keys 560 (signed 0).u 3 := by
  constructor
  · constructor <;> simp [window,bases,signed,exampleTable,apart]
  all_goals simp [window,bases,signed,exampleTable,apart]

private theorem pairWidth (j : ℕ) : Radix.PairFits (window (signed j)) (signed j).u := by
  have l := (signed_small j).layout
  apply pairs l
  have le := Setup.size_self (signed j).u
  change (signed j).u.size ≤ (signed j).width
  have h : (signed j).u = 3 := rfl
  unfold Table.width
  omega

theorem toMiddle :
    let a := signed 1
    Runs (window a) withMiddle (image a) (a.clock+(a.radixBits*(65*a.u+27)+70*a.u+24))
      (writes a ∪ Middle.sortWrites bases 560 a.key a.side) (fun v =>
        v 22 = 1 ∧ v 600 = 1 ∧ v 601 = 0 ∧ v 602 = 1 ∧
        v 580 = 1 ∧ v 581 = 1 ∧ v 582 = 0) := by
  have h := signed_small 1
  apply (middle_run h.layout h.input (ids 1) middleSpace (pairWidth 1)
    (by unfold apart; decide) rfl rfl rfl).result
  intro v _ b
  have res := b.answers.physical
  have hit := res.read 0 (by decide)
  have home := b.dictionary.stored
  exact ⟨res.count.trans (by decide),hit.1.trans (by decide),hit.2.1.trans (by decide),
    hit.2.2.trans (by decide),(home ⟨0,by decide⟩).trans (by decide),
    (home ⟨1,by decide⟩).trans (by decide),(home ⟨2,by decide⟩).trans (by decide)⟩

theorem toRoot :
    let a := signed 0
    Runs (window a) withRoot (image a) (a.clock+(a.radixBits*(65*a.u+27)+61*a.u+20*3+29))
      (writes a ∪ RootPass.sortWrites bases 560 a.key a.side 3) (fun v =>
        v 202 = 3 ∧ v 204 = 2 ∧ v 205 = 603 ∧ WordsAt v 600 [1,0,1]) := by
  have h := signed_small 0
  apply (root_run h.layout h.input (ids 0) rootSpace (pairWidth 0)
    (by unfold apart; decide) rfl rfl rfl rfl).result
  intro v _ b
  have r := b.result
  have triple := r.out
  have hits : Burst.encode (Chronology.rootPass (Middle.byHome (signed 0).key)
      (signed 0).side 3).out = [1,0,1] := by decide
  rw [hits] at triple
  exact ⟨r.idx.trans (by decide),r.quota.trans (by decide),r.ptr.trans (by decide),triple⟩

end Tests

end CVPRelease.RouteKeysRAM
