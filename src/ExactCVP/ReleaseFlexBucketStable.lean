import ExactCVP.ReleaseFlexBucketFrame

/-! # Key production and the two stable counting sorts at high addresses -/

namespace CVPRelease.FlexBucket.Batch

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Pilot Pilot.R

variable {u n k : ℕ} (I : Batch u n k) {m z : Memory}

def Keyed (m : Memory) : Prop :=
  I.Desc m ∧ B.KeysAt m I.l I.f ∧ B.KeysAt m I.r I.g

def Sorted (m : Memory) : Prop :=
  I.Desc m ∧ B.SortedAt m I.h (2^k) I.f ∧ B.SortedAt m I.j (2^k) I.g

theorem keyed_run (good : Good u k) (hp : 258 ≤ I.p) (loaded : I.Loaded m) :
    Runs I.win B.hashCode m ((u+1)*(n+1)*(k+1)*22) I.Writes I.Keyed := by
  obtain ⟨d,ta,te,tx⟩ := loaded
  have low := I.low_l hp
  have top := I.address_fit good
  have endOut := I.out_eq
  have hr : I.r = I.l+u := rfl
  have cap := good.buckets
  have path := FlexBucket.hash_run (w := I.win) d ta te tx (by unfold ap; omega)
    (by unfold ep ap; omega) le_rfl (Nat.le_add_right ..) le_rfl le_rfl
    (by omega) (by omega)
  apply path.mono _ (B.HashRAM.hashTicks_bound ..)
  · rintro t fr keys
    refine ⟨I.desc_frame d ?_, keys⟩
    intro a ha hb
    exact fr a (by simp only [Finset.mem_union, mem_rg, mem_temps]; omega)
  · intro a ha
    rw [mem_writes]
    simp only [Finset.mem_union, mem_rg, mem_temps] at ha
    omega

theorem desc_keep_sort {p : ℕ} (hp : 257 < p) (hd : I.Desc m)
    (fr : SameOutside (byKeyWrites u (2^k) p) m z) : I.Desc z := by
  apply I.desc_frame hd
  intro a ha hb
  exact fr a (by simp only [byKeyWrites, Finset.mem_union, mem_temps, mem_rg]; omega)

/-- The first sort preserves the right-hand keys. The second preserves
the full first table, including every in-bucket source position. -/
theorem bothSort_run (good : Good u k) (hp : 258 ≤ I.p) (input : I.Keyed m) :
    Runs I.win R.Input.bothSort m ((3+41*(u+1))+(3+41*(u+1))) I.Writes I.Sorted := by
  obtain ⟨de,left,right⟩ := input
  have pow0 : (0:ℤ) ≤ ((2^k:ℕ):ℤ) := Int.natCast_nonneg _
  obtain ⟨_,ru,_,rC,_,_,_,_,a,_,c,_,_⟩ := id de
  have low := I.low_l hp
  have high := I.low_h hp
  have endh : I.h + 2^k + 2^k + u = I.j := rfl
  have hl : I.l+u = I.r := rfl
  have hr : I.r+u = I.h := rfl
  have top := I.mid_le good
  have first := byKey_run (w := I.win) (s := ⟨209, by decide⟩) (d := ⟨211, by decide⟩)
    good I.f_lt (.inl rfl) (.inl rfl) ru rC a c left low (by omega) (by omega)
  have both := first.seq (t₂ := byKey ⟨210, by decide⟩ ⟨212, by decide⟩)
    (F := byKeyWrites u (2^k) I.j) (j := 3+41*(u+1)) (next := I.Sorted) (by
      intro s fs out
      have de' := I.desc_keep_sort high de fs
      have right' : B.KeysAt s I.r I.g := by
        intro i
        exact (fs _ (by simp only [byKeyWrites, Finset.mem_union, mem_rg, mem_temps]; omega)).trans (right i)
      obtain ⟨_,ru',_,rC',_,_,_,_,_,b',_,d',_⟩ := id de'
      have second := byKey_run (w := I.win) (s := ⟨210, by decide⟩) (d := ⟨212, by decide⟩)
        good I.g_lt (.inr rfl) (.inr rfl) ru' rC' b' d' right' (by omega) (by omega) top
      apply second.result
      intro z fz res
      refine ⟨I.desc_keep_sort (p := I.j) (by omega) de' fz, sortedKeep out ?_, res⟩
      intro i hi hit
      exact fz i (by simp only [byKeyWrites, Finset.mem_union, mem_temps, mem_rg]; omega))
  apply both.mono _ le_rfl (fun _ _ h => h)
  intro i hi
  rw [mem_writes, out]
  simp only [byKeyWrites, Finset.mem_union, mem_rg, mem_temps] at hi
  omega

#print axioms R.Input.bothSort
#print axioms keyed_run
#print axioms bothSort_run

end CVPRelease.FlexBucket.Batch
