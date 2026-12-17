import ExactCVP.ReleaseDistinctEmit

/-!
# One row of the traversal

An output buffer describes both the emitted prefix and the unchanged suffix
in terms of the memory before the scan. There are no initial contents
required at the output address.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Distinct

variable {w : Window} {u src ids out k : ℕ} {f : Fin u → ℕ} {m s : Memory}
variable {xs ys : List (Fin u)} {p : Option ℕ} {i : Fin u}
variable {before : Memory}

structure Buffer (before : Memory) (out : ℕ) (ys : List (Fin u)) (s : Memory) : Prop where
  written : Radix.IDs s out ys
  count : s 22 = (ys.length : ℤ)
  untouched : ∀ j, ys.length ≤ j → j < u → s (out+j) = before (out+j)

def working : Finset ℕ := Radix.motion ∪ Radix.auxRegs

theorem mem_working {a : ℕ} : a ∈ working ↔
    a = 20 ∨ a = 21 ∨ (23 ≤ a ∧ a < 30) ∨ a = 256 := by
  simp only [working, Radix.motion, Radix.auxRegs, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, mem_rg, show ctl = 256 from rfl]
  omega

theorem Buffer.keep (h : Buffer before out ys m) (high : 256 < out)
    (fr : SameOutside working m s) : Buffer before out ys s := by
  have eq (j : ℕ) := fr (out+j) (by rw [mem_working]; omega)
  exact ⟨fun j hj => (eq j).trans (h.written j hj),
    (fr 22 (by simp [mem_working])).trans h.count,
    fun j hj hu => (eq j).trans (h.untouched j hj hu)⟩

theorem Buffer.snoc (h : Buffer before out ys m) (high : 256 < out)
    (fr : SameOutside (storeWrites (out+ys.length)) m s)
    (last : s (out+ys.length) = (i.val : ℤ)) (count : s 22 = ((ys.length+1 : ℕ) : ℤ)) :
    Buffer before out (ys ++ [i]) s := by
  have eq (j : ℕ) (ne : j ≠ ys.length) := fr (out+j) (by
    simp only [storeWrites, Finset.mem_insert, Finset.mem_singleton]
    omega)
  refine ⟨?_, by simpa using count, ?_⟩
  · intro j hj
    by_cases lt : j < ys.length
    · rw [List.getElem_append_left lt]
      exact (eq j lt.ne).trans (h.written j lt)
    · have e : j = ys.length := by simp at hj; omega
      subst j
      simpa using last
  · intro j hj hu
    simp only [List.length_append, List.length_singleton] at hj
    exact (eq j (by omega)).trans (h.untouched j (by omega) hu)

def Cursor (before : Memory) (out : ℕ) (ys : List (Fin u)) (p : Option ℕ) (s : Memory) :=
  Buffer before out ys s ∧ Prev p s

theorem Cursor.keep (h : Cursor before out ys p m) (high : 256 < out)
    (fr : SameOutside Radix.motion m s) : Cursor before out ys p s :=
  ⟨h.1.keep high (fr.mono Finset.subset_union_left),
   (fr 26 (by simp [Radix.motion, show ctl = 256 from rfl])).trans h.2.1,
   (fr 29 (by simp [Radix.motion, show ctl = 256 from rfl])).trans h.2.2⟩

theorem choose_run (lay : Layout w src ids out f) (dest : m 204 = (out : ℤ))
    (space : ys.length < u) (le : ∀ d, p = some d → d ≤ f i)
    (h : Cursor before out ys (some (f i)) m) (id : m 24 = (i.val : ℤ))
    (unit : m 23 = 1) (flag : m 27 = gap p (f i)) :
    Runs w (.whilePos r[27] (block emitOps)) m 10 (Radix.inner out u)
      (Cursor before out (if p = some (f i) then ys else ys ++ [i]) (some (f i))) := by
  have high := lay.high
  obtain ⟨positive, width⟩ := gap_spec le lay.room (lay.width i)
  rw [← flag] at positive width
  apply guarded_run lay.room (by simp [Radix.inner]) width
  · intro v hv
    exact hv.keep high ((SameOutside.refl Radix.motion v).update (by simp [Radix.motion]) 1)
  · intro off
    rw [ite_eq_left (not_ne_iff.mp (mt positive.mpr off))]
    exact h
  · intro on
    rw [ite_eq_right (positive.mp on)]
    refine (emit_run lay dest space h.1.count id unit).mono (store_inner space) le_rfl ?_
    rintro v fr ⟨last, count, zero⟩
    have eq (a : ℕ) (ha : a = 26 ∨ a = 29) := fr a (by
      simp only [storeWrites, Finset.mem_insert, Finset.mem_singleton]
      omega)
    exact ⟨⟨h.1.snoc high fr last count, (eq _ (by decide)).trans h.2.1,
      (eq _ (by decide)).trans h.2.2⟩, zero⟩

/-- Read the row from the current array, compare its key, then perform at
most one store. The control cost of the outer sweep is accounted for separately. -/
theorem visit_run (lay : Layout w src ids out f) (args : Args m src ids out u)
    (keys : KeysAt m src f) (hk : k < u) (idx : m 20 = (k : ℤ))
    (word : m (ids+k) = (i.val : ℤ)) (unit : m 23 = 1) (space : ys.length < u)
    (le : ∀ d, p = some d → d ≤ f i) (h : Cursor before out ys p m) :
    Runs w visit m 18 (Radix.inner out u)
      (Cursor before out (if p = some (f i) then ys else ys ++ [i]) (some (f i))) := by
  have read := read_run lay args keys hk idx word
  have sub : ({24,25} : Finset ℕ) ∪ ({26,27,29} ∪ Radix.inner out u) ⊆ Radix.inner out u := by
    simp [Finset.insert_subset_iff, Radix.inner, Radix.auxRegs]
  refine Runs.mono ?_ sub (le_refl 18) (fun _ _ a => a)
  apply read.seq (j := 4+10)
  rintro v fr ⟨id, key⟩
  have prev : Prev p v := ⟨(fr _ (by simp)).trans h.2.1, (fr _ (by simp)).trans h.2.2⟩
  apply (compare_run lay.room (lay.width i) le prev key).seq (j := 10)
  rintro z fr' ⟨hp, flag⟩
  have both := fr.union_trans fr'
  have keep : SameOutside working m z := both.mono (by
    simp [Finset.insert_subset_iff, mem_working])
  exact choose_run lay ((both _ (by simp)).trans args.dest) space le
    ⟨h.1.keep lay.high keep, hp⟩ ((fr' _ (by simp)).trans id)
    ((both _ (by simp)).trans unit) flag

end CVPRelease.Distinct
