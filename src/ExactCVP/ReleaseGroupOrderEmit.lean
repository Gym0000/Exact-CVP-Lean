import ExactCVP.ReleaseGroupOrderRead

/-!
# Appending one pair

The counter is in pairs, so the first store is to out + 2 * count.
The two stores precede the increment. The last instruction clears the guard.
-/

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open Pilot.B (KeysAt)

namespace CVPRelease.GroupOrder
open Slots (home)
open StableLast (Area lastIDs)

variable {w : Window} {u src dst tab stop out b k : ℕ} {f : Fin u → ℕ}
variable {m v z : Memory} {i : Fin u} {xs ys : List (Fin u)}

def addressOps : Ops := [.add r[28] r[204] r[22], .add r[28] r[28] r[22]]

def storeOps : Ops :=
  [.store r[28] r[24], .add r[28] r[28] r[23], .store r[28] r[25],
   .add r[22] r[22] r[23], .const r[27] 0]

def emit : Text := .seq (block addressOps) (block storeOps)

def pairWrites (p : ℕ) : Finset ℕ := {p,p+1,28,22,27}

theorem pair_inner {g : ℕ} (space : k < g) :
    pairWrites (out+2*k) ⊆ Radix.inner out (2*g) := by
  intro x hx
  simp only [pairWrites, Radix.inner, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_union, Radix.auxRegs, mem_rg] at hx ⊢
  omega

theorem address_run (a : Area w out (2*u)) (hk : k < u)
    (dest : m 204 = (out : ℤ)) (num : m 22 = (k : ℤ)) :
    Runs w (block addressOps) m 2 {28} (fun v => v 28 = ((out+2*k : ℕ) : ℤ)) := by
  have room := a.room
  have hi := a.bound
  have wo : addressBits out ≤ (w.env 0).width := address_word (by omega)
  have wk : addressBits k ≤ (w.env 0).width := address_word (by omega)
  have wp := plus_width (w := w) (x := out) (y := k) (by omega)
  apply Runs.block
  · simp [addressOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, dest, num, wo, wk, wp]
    omega
  · simp [addressOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [addressOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, dest, num]
    omega

theorem store_run {p start len : ℕ} (lo : 256 < p) (hi : p+1 < w.hi)
    (ws : start ≤ w.hi) (wl : len ≤ w.hi) (wk : k < w.hi)
    (ptr : m 28 = (p : ℤ)) (num : m 22 = (k : ℤ))
    (st : m 24 = (start : ℤ)) (size : m 25 = (len : ℤ)) (one : m 23 = 1) :
    Runs w (block storeOps) m 5 (pairWrites p) (fun v =>
      v p = (start : ℤ) ∧ v (p+1) = (len : ℤ) ∧ v 22 = ((k+1 : ℕ) : ℤ) ∧ v 27 = 0) := by
  have addr : ((p : ℤ)+1).toNat = p+1 := by omega
  have left (j : ℕ) (hj : j ≤ 256) : j ≠ p := by omega
  have right (j : ℕ) (hj : j ≤ 256) : j ≠ p+1 := by omega
  have ne (j : ℕ) (hj : j ≤ 256) : p ≠ j := by omega
  have ne' (j : ℕ) (hj : j ≤ 256) : p+1 ≠ j := by omega
  have vp : addressBits p ≤ (w.env 0).width := address_word (by omega)
  have vq : bits ((p : ℤ)+1) ≤ (w.env 0).width := by
    simpa using address_word (w := w) hi.le
  have vs : addressBits start ≤ (w.env 0).width := address_word ws
  have vl : addressBits len ≤ (w.env 0).width := address_word wl
  have vk : addressBits k ≤ (w.env 0).width := address_word wk.le
  have v1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  apply Runs.block
  · simp [storeOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, ptr, num, st, size, one, addr, left, right,
      vp, vq, vs, vl, vk, v1, show bits (0 : ℤ) = 0 from rfl]
    omega
  · simp [storeOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval, Finsupp.update_apply,
      ptr, one, addr, left, pairWrites]
  · simp [storeOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      ptr, num, st, size, one, addr, left, right, ne, ne']

/-- Exact two-word view at a physical address. -/
def PairAt (m : Memory) (p : ℕ) (d : ℕ × ℕ) : Prop :=
  m p = (d.1 : ℤ) ∧ m (p+1) = (d.2 : ℤ)

theorem emit_run (a : Area w out (2*u)) (hk : k < u)
    (dest : m 204 = (out : ℤ)) (num : m 22 = (k : ℤ))
    (st : m 24 = (home f i : ℤ)) (size : m 25 = (Slots.multiplicity f (f i) : ℤ))
    (one : m 23 = 1) :
    Runs w emit m 7 (pairWrites (out+2*k)) (fun v =>
      PairAt v (out+2*k) (descriptor f i) ∧ v 22 = ((k+1 : ℕ) : ℤ) ∧ v 27 = 0) := by
  have low := a.high
  have high := a.bound
  have len := Slots.home_bound f i
  have sub : ({28} : Finset ℕ) ∪ pairWrites (out+2*k) ⊆ pairWrites (out+2*k) :=
    Finset.union_subset (by simp [pairWrites]) (Finset.Subset.refl _)
  refine Runs.mono ?_ sub (le_refl 7) (fun _ _ h => h)
  apply (address_run a hk dest num).seq (j := 5)
  intro v fr addr
  apply (store_run (by omega) (by omega) (by omega) (by omega) (by omega) addr
    ((fr _ (by simp)).trans num) ((fr _ (by simp)).trans st)
    ((fr _ (by simp)).trans size) ((fr _ (by simp)).trans one)).result
  exact fun _ _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩

/-- The buffer records every descriptor by its original ID, including
the order. Its suffix will be protected by the enclosing write set. -/
structure Buffer (out : ℕ) (f : Fin u → ℕ) (xs : List (Fin u)) (m : Memory) : Prop where
  count : m 22 = (xs.length : ℤ)
  pairs : ∀ j (hj : j < xs.length), PairAt m (out+2*j) (descriptor f xs[j])

theorem Buffer.keep (h : Buffer out f xs m) (high : 256 < out)
    (fr : SameOutside Distinct.working m v) : Buffer out f xs v := by
  refine ⟨(fr _ (by rw [Distinct.mem_working]; omega)).trans h.count, ?_⟩
  intro j hj
  exact ⟨(fr _ (by rw [Distinct.mem_working]; omega)).trans (h.pairs j hj).1,
    (fr _ (by rw [Distinct.mem_working]; omega)).trans (h.pairs j hj).2⟩

theorem Buffer.snoc (h : Buffer out f xs m) (high : 256 < out)
    (fr : SameOutside (pairWrites (out+2*xs.length)) m v)
    (last : PairAt v (out+2*xs.length) (descriptor f i))
    (num : v 22 = ((xs.length+1 : ℕ) : ℤ)) : Buffer out f (xs ++ [i]) v := by
  refine ⟨by simpa using num, ?_⟩
  intro j hj
  by_cases lt : j < xs.length
  · rw [List.getElem_append_left lt]
    have keep (p : ℕ) (lo : 256 < p) (hi : p < out+2*xs.length) :=
      fr p (by simp only [pairWrites, Finset.mem_insert, Finset.mem_singleton]; omega)
    exact ⟨(keep _ (by omega) (by omega)).trans (h.pairs j lt).1,
      (keep _ (by omega) (by omega)).trans (h.pairs j lt).2⟩
  · have e : j = xs.length := by simp at hj; omega
    subst j
    simpa using last

#print axioms emit
#print axioms emit_run

end CVPRelease.GroupOrder
