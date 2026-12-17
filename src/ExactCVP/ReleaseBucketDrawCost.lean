import ExactCVP.ReleaseBucketDrawRun

/-! # Logarithmic charges on all supported prefixes

Only the binary sizes of the four used arguments and of the caller image
enter the unit price. The number of transitions is linear in the tape
length plus one, even when the signed rows are arbitrarily wide.
-/

namespace CVPRelease.BucketDraw

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TapeRAM

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds

variable {P : LinftySVP.Algorithm.Program} {s z y : LinftySVP.Algorithm.State} {u n Q p b C i : ℕ}
  {ret : Tape (len u n) → LinftySVP.Algorithm.State}

def width (u n Q p C : ℕ) := u.size + n.size + Q.size + p.size + C.size + 5

def logPrice (B : ℕ) := 1 + 3*B + (2*B + 3)^2

def cost (u n Q p C : ℕ) := logPrice (width u n Q p C) * (15*len u n + 37)

theorem k_size (pos : 0 < u) : k u + 1 = u.size := by
  apply Nat.le_antisymm
  · have lt : u < 2^u.size := Nat.size_le.mp le_rfl
    have low : 2^k u ≤ u := cap_le pos le_rfl
    exact Nat.lt_of_not_ge fun ge => Nat.not_le_of_gt lt
      ((Nat.pow_le_pow_right (by decide) ge).trans low)
  · exact Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) u)

theorem ticks_le (u n : ℕ) : ticks u n ≤ 15*len u n + 37 := by
  rw [ticks_eq, len]
  omega

theorem ceiling_size (pos : 0 < u) :
    (ceiling u n Q p).size ≤ u.size + n.size + Q.size + p.size + 5 := by
  let B := u.size + n.size + Q.size + p.size
  have small (x : ℕ) (hx : x.size ≤ B) : x < 2^B := Nat.size_le.mp hx
  have hu := small u (by unfold B; omega)
  have hn := small n (by unfold B; omega)
  have hQ := small Q (by unfold B; omega)
  have hp := small p (by unfold B; omega)
  have prod : u*n ≤ 2^B := by
    have pu : u < 2^u.size := Nat.size_le.mp le_rfl
    have pn : n < 2^n.size := Nat.size_le.mp le_rfl
    have le := Nat.mul_le_mul pu.le pn.le
    rw [← pow_add] at le
    exact le.trans (Nat.pow_le_pow_right (by decide) (by unfold B; omega))
  have low := cap_le pos (le_refl (k u))
  have kw := index_le pos (le_refl (k u))
  have mat := Nat.mul_le_mul_right n kw
  change (ceiling u n Q p).size ≤ B + 5
  rw [Nat.size_le, pow_add]
  unfold ceiling out j h r l xp ep
  omega

theorem addresses_le (pos : 0 < u) :
    (max (p + len u n) C).size ≤ width u n Q p C := by
  have start : p + len u n ≤ ceiling u n Q p := by
    rw [← xp_eq]
    unfold ceiling out j h r l
    have := Nat.zero_le ((2 : ℕ)^k u)
    omega
  rcases le_total (p + len u n) C with le | le
  · rw [max_eq_right le]
    unfold width
    omega
  · rw [max_eq_left le]
    apply (Nat.size_le_size start).trans
    apply (ceiling_size pos).trans
    unfold width
    omega

theorem unit_le (pos : 0 < u) (high : 257 < p) :
    (win u n Q p high).unit C ≤ logPrice (width u n Q p C) := by
  have a := addresses_le (n := n) (Q := Q) (p := p) (C := C) pos
  have v := ceiling_size (n := n) (Q := Q) (p := p) pos
  change 1 + 3*(max (p+len u n) C).size +
    ((ceiling u n Q p).size + (max (p+len u n) C).size + 2 + 1)^2 ≤ _
  unfold logPrice
  apply Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ a) _)
  apply Nat.pow_le_pow_left
  unfold width at *
  omega

theorem charge_le (pos : 0 < u) (high : 257 < p) :
    (win u n Q p high).unit C * ticks u n ≤ cost u n Q p C :=
  Nat.mul_le_mul (unit_le pos high) (ticks_le u n)

theorem paid {high : 257 < p}
    (path : Physical (win u n Q p high) P s u n Q p z ret) (pos : 0 < u) :
    PrefixSafe P s (ticks u n) (cost u n Q p P.length) (writes u n p) := by
  intro i hi y hy
  obtain ⟨live, fr, time, peak, storage⟩ := path.call.prefix_resources i hi y hy
  have le := charge_le (n := n) (Q := Q) (C := P.length) pos high
  exact ⟨live, fr, by omega, by omega, by omega⟩

theorem prefix_bounds {high : 257 < p}
    (path : Physical (win u n Q p high) P s u n Q p z ret) (pos : 0 < u) :
    PrefixBounds P s (ticks u n) (p + len u n) (2*width u n Q p P.length + 2) := by
  apply path.call.bounds.mono le_rfl
  change (ceiling u n Q p).size + (max (p + len u n) P.length).size + 2 ≤ _
  have a := addresses_le (n := n) (Q := Q) (p := p) (C := P.length) pos
  have v := ceiling_size (n := n) (Q := Q) (p := p) pos
  unfold width at *
  omega

/-- The frame covers each prefix, even a partial tape. Any disjoint
high interval may hold arbitrary signed words. -/
theorem preserve_words {m v : LinftySVP.Algorithm.Memory} {xs : List ℤ}
    (fr : SameOutside (writes u n p) m v) (hb : 256 < b)
    (sep : apart b xs.length p (len u n)) (rows : WordsAt m b xs) : WordsAt v b xs := by
  intro a
  apply Eq.trans _ (rows a)
  apply high_frame fr _ (by omega)
  rw [xp_eq]
  rcases sep with left | right <;> omega

theorem preserve_prefix {w : Window}
    (path : Physical w P s u n Q p z ret) (high : 257 < p) (e : Entry s.mem u n Q b p)
    (hi : i ≤ ticks u n) (hy : y ∈ (run P i s).support) :
    Entry y.mem u n Q b p ∧
    (∀ a, 256 < a → (a < p ∨ xp u n p ≤ a) → y.mem a = s.mem a) ∧
    ∀ xs : List ℤ, 256 < b → apart b xs.length p (len u n) →
      WordsAt s.mem b xs → WordsAt y.mem b xs := by
  have fr := path.call.writes.frame i hi y hy
  exact ⟨entry_frame high fr e, high_frame fr, fun _ => preserve_words fr⟩

#print axioms k_size
#print axioms charge_le
#print axioms paid
#print axioms prefix_bounds
#print axioms preserve_prefix

end CVPRelease.BucketDraw

