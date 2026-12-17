import ExactCVP.ReleaseSvcRatePrice

/-!
# Pointwise bounds for varying calls

Monotonicity here concerns the explicit physical price in its numerical
arguments. It places no monotonicity requirement on a solver's running time.
-/

namespace CVPRelease.SvcRate

open CVP.Parameters
open LinftySVP.Algorithm (addressBits)

private theorem bits_mono {i j : ℕ} (h : i ≤ j) : addressBits i ≤ addressBits j :=
  Nat.size_le_size h

private theorem journal_mono {F F' : ℕ} (h : F ≤ F') (xs : List ℕ) :
    Guest.logBits F xs ≤ Guest.logBits F' xs := by
  induction xs with
  | nil => exact le_rfl
  | cons i xs ih =>
    simp only [Guest.logBits, List.map_cons, List.sum_cons] at ih ⊢
    exact Nat.add_le_add (Nat.add_le_add_right (bits_mono (Nat.add_le_add_right h _)) _) ih

private theorem range_mono {F F' k k' : ℕ} (hF : F ≤ F') (hk : k ≤ k') :
    Guest.logBits F (List.range k) ≤ Guest.logBits F' (List.range k') :=
  (journal_mono hF _).trans (LinkRate.logBits_range_mono F' hk)

attribute [local gcongr] bits_mono

private theorem linked_mono {F F' b b' size size' c c' t t' k k' : ℕ}
    (hF : F ≤ F') (hb : b ≤ b') (hs : size ≤ size') (hc : c ≤ c')
    (ht : t ≤ t') (hk : k ≤ k') :
    Export.linkedBudget F b size c t (List.range k) ≤
      Export.linkedBudget F' b' size' c' t' (List.range k') := by
  simp only [Export.linkedBudget, Invoke.allowance, Simulation.price, Export.overhead,
    Simulation.boundary, List.length_range]
  gcongr
  exact range_mono hF hk

/-- Enlarge the three addresses, code size, query length and time independently.
The time comparison must be supplied for the particular query being priced. -/
theorem price_mono {F F' p p' pc pc' size size' l l' t t' : ℕ}
    (hF : F ≤ F') (hp : p ≤ p') (hb : pc ≤ pc') (hs : size ≤ size')
    (hl : l ≤ l') (ht : t ≤ t') :
    Decode.price F p pc size l t ≤ Decode.price F' p' pc' size' l' t' := by
  simp only [Decode.price_eq, Tags.price, Tags.allowance, Tags.gatePC, VectorCall.price,
    VectorCall.setupPrice, ShortBits.cap_eq]
  gcongr
  apply linked_mono <;> gcongr

/-- A path may use the whole journal for clearing, but the output loop
runs for at most the square of the input length. -/
theorem ticks_le_price (F p pc size l t : ℕ) :
    Decode.ticks l t ≤ Decode.price F p pc size l t := by
  let c := ShortBits.cap l
  let k := l + 1 + (t + 1)
  let b := Simulation.boundary (pc + 17) size
  have install := Nat.le_mul_of_pos_right (308 * (l + 1))
    (show 0 < 1 + addressBits F + addressBits (pc + 2) by omega)
  have invoke := LinkRate.ticks_le_allowance F (pc + 17) size t (List.range (l+1))
  have copy := Nat.le_mul_of_pos_right (1 + min c k)
    (show 0 < 1 + addressBits F + addressBits b by omega)
  have erase := Nat.le_mul_of_pos_right (k+1)
    (show 0 < 1 + addressBits F + addressBits k + addressBits (b+20) by omega)
  have gate := Nat.le_mul_of_pos_right (1+c)
    (show 0 < 1 + addressBits F + addressBits (Tags.gatePC pc size) by omega)
  have tail := Nat.le_mul_of_pos_left (Decode.fuel c)
    (show 0 < 1 + 3 * addressBits F + (c + 5 * addressBits F + 6)^2 + 7 by omega)
  dsimp only [c, k, b] at copy erase gate tail
  simp only [Decode.ticks, Tags.ticks, Tags.steps_eq, VectorCall.ticks, Install.ticks,
    Export.linkedFuel, Export.suffixFuel, Clear.steps, List.length_range, Decode.price,
    Tags.price, Tags.allowance, VectorCall.price, Export.linkedBudget, Export.overhead,
    Decode.overhead]
  omega

/-- A single bound on actual parameters also covers arbitrary choices made
along different paths. No address is used as a multiplicity. -/
theorem price_rate_bounded {F p pc l t B P I M T : Cost} {ρ b a r : ℝ}
    (hr : 0 ≤ ρ) (hB : HasRate B b) (hP : HasRate P a) (hI : HasRate I r)
    (hM : HasRate M 0) (hT : HasRate T ρ)
    (hF : ∀ n L, F n L ≤ B n L) (hp : ∀ n L, p n L ≤ P n L)
    (hb : ∀ n L, pc n L ≤ I n L) (hl : ∀ n L, l n L ≤ M n L)
    (ht : ∀ n L, t n L ≤ T n L) (size : ℕ) :
    HasRate (fun n L => Decode.price (F n L) (p n L) (pc n L) size (l n L) (t n L)) ρ :=
  (price_rate hr hB hP hI hM hT size).mono fun n L =>
    price_mono (hF n L) (hp n L) (hb n L) le_rfl (hl n L) (ht n L)

#print axioms price_mono
#print axioms ticks_le_price
#print axioms price_rate_bounded

end CVPRelease.SvcRate
