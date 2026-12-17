import ExactCVP.Base
import ExactCVP.ReleaseRadixIterate

/-!
# Stable RAM scatter by a binary place

Register 200 points at the key table, 201 at the output, 202 holds the row
count and 203 the place. Register 205 returns the split as a zero-based offset.
`direct` takes IDs in table order. `indirect` reads an additional array at the
address in 204. `inPlace` reads and rewrites the array at the address in 201.

A caller can also set 203 to one and 206 to the bit count, then use `sortIDs`
for the entire stable sort of the array in 201. Its final place is 2^b.

All four programs are closed fixed texts. The single-plane run lemmas give tighter bounds
and work for general word-sized divisors. The entry theorems below specialize
to bounded keys and binary places, with no allocation indexed by a key.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.Radix

variable {w : Window} {u src dst q p j b : ℕ} {f : Fin u → ℕ} {m : Memory}
variable {xs : List (Fin u)}

theorem stable_scatter (lay : Layout w src dst u b j) (bound : ∀ i, f i < 2^b)
    (args : Args m src dst u (2^j)) (keys : KeysAt m src f) :
    Runs w direct m (56*(u+1)) (writes dst u) (Result src dst (2^j) f (List.finRange u)) :=
  (direct_run (lay.fits bound) args keys).mono (Finset.Subset.refl _) (by omega) (fun _ _ h => h)

theorem stable_scatter_indirect (lay : Layout w src dst u b j) (bound : ∀ i, f i < 2^b)
    (args : Args m src dst u (2^j)) (keys : KeysAt m src f) (len : xs.length = u)
    (sep : Separate w q dst u) (ptr : m 204 = (q : ℤ)) (input : WordsAt m q (encode xs)) :
    Runs w indirect m (56*(u+1)) (writes dst u)
      (fun v => Result src dst (2^j) f xs v ∧ WordsAt v q (encode xs) ∧ v 204 = (q : ℤ)) :=
  (indirect_run (lay.fits bound) args keys len sep ptr input).mono
    (Finset.Subset.refl _) (by omega) (fun _ _ h => h)

theorem stable_scatter_inPlace (lay : Layout w src dst u b j) (bound : ∀ i, f i < 2^b)
    (wide : PairFits w u) (args : Args m src dst u (2^j)) (keys : KeysAt m src f)
    (len : xs.length = u) (input : WordsAt m dst (encode xs)) :
    Runs w inPlace m (65*(u+1)) (writes dst u) (Result src dst (2^j) f xs) :=
  (inPlace_run (lay.fits bound) wide args keys len input).mono
    (Finset.Subset.refl _) (by omega) (fun _ _ h => h)

/-- Expose the two filters directly in the postcondition. -/
theorem Result.filters (r : Result src dst p f xs m) :
    WordsAt m dst (encode ((xs.filter fun i => f i / p % 2 == 0) ++
      (xs.filter fun i => f i / p % 2 == 1))) ∧
      m 205 = ((xs.filter fun i => f i / p % 2 == 0).length : ℤ) :=
  ⟨r.output, r.split⟩

theorem all_zero (h : ∀ i ∈ xs, f i / p % 2 = 0) :
    scatter f p xs = xs ∧ (bucket f p false xs).length = xs.length := by
  have z : bucket f p false xs = xs :=
    List.filter_eq_self.mpr (by intro i hi; simp [select, h i hi])
  have o : bucket f p true xs = [] :=
    List.filter_eq_nil_iff.mpr (by intro i hi; simp [select, h i hi])
  simp [scatter, z, o]

theorem all_one (h : ∀ i ∈ xs, f i / p % 2 = 1) :
    scatter f p xs = xs ∧ (bucket f p false xs).length = 0 := by
  have z : bucket f p false xs = [] :=
    List.filter_eq_nil_iff.mpr (by intro i hi; simp [select, h i hi])
  have o : bucket f p true xs = xs :=
    List.filter_eq_self.mpr (by intro i hi; simp [select, h i hi])
  simp [scatter, z, o]

theorem constant_keys {c : ℕ} (h : ∀ i ∈ xs, f i = c) :
    scatter f p xs = xs := by
  have bit : c / p % 2 = 0 ∨ c / p % 2 = 1 := by omega
  rcases bit with bit | bit
  · exact (all_zero (f := f) (p := p) (xs := xs) (fun i hi => by rw [h i hi, bit])).1
  · exact (all_one (f := f) (p := p) (xs := xs) (fun i hi => by rw [h i hi, bit])).1

theorem above_keys (bound : ∀ i, f i < 2^b) (high : b ≤ j) :
    scatter f (2^j) xs = xs ∧ (bucket f (2^j) false xs).length = xs.length := by
  apply all_zero
  intro i _
  rw [Nat.div_eq_of_lt ((bound i).trans_le (Nat.pow_le_pow_right (by decide) high))]

end CVPRelease.Radix
