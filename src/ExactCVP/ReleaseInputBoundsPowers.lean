import ExactCVP.ReleaseInputBoundsGreedy

/-!
# Substitution into the grid and movement polynomials

Keeping the two dimensions at degree one and the basis wire at degree
five gives degree ten for the tape height, forty for a decoded field,
and forty-one for a complete movement wire.
-/

namespace CVPRelease.InputBounds

variable {m n L g : ℕ}

theorem basisWire_eq (L : ℕ) : basisWire L = base L ^ 5 := rfl

theorem le_power (L : ℕ) {d : ℕ} (hd : 1 ≤ d) : base L ≤ base L ^ d := by
  simpa only [pow_one] using base_pow L hd

theorem one_le_power (L d : ℕ) : 1 ≤ base L ^ d := one_le_pow₀ (base_pos L)

theorem to_base {a : ℕ} (ha : a ≤ L) : a ≤ base L :=
  ha.trans ((Nat.le_add_right L 3).trans (le_base L))

theorem height_poly (hm : m ≤ L) (hn : n ≤ L) (hg : g ≤ basisWire L) :
    Grid.matrixHeight m n g ≤ 10 * base L ^ 7 := by
  have h1 := one_le_power L 7
  have hb := le_power L (d := 7) (by decide)
  have hf := base_pow L (a := 5) (b := 7) (by decide)
  calc
    _ ≤ Grid.matrixHeight (base L) (base L) (base L ^ 5) := by
      unfold Grid.matrixHeight Grid.height Grid.denomBits
      have hm' := to_base hm
      have hn' := to_base hn
      rw [basisWire_eq] at hg
      gcongr
    _ ≤ _ := by
      unfold Grid.matrixHeight Grid.height Grid.denomBits
      ring_nf
      omega

theorem steps_poly (hm : m ≤ L) (hn : n ≤ L) (hg : g ≤ basisWire L) :
    Grid.steps n (Grid.matrixHeight m n g) ≤ 20 * base L ^ 8 := by
  calc
    _ ≤ 2 * base L * (10 * base L ^ 7) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (to_base hn)) (height_poly hm hn hg)
    _ = _ := by ring

theorem stored_poly (hm : m ≤ L) (hn : n ≤ L) (hg : g ≤ basisWire L) :
    Grid.storedBits n (Grid.matrixHeight m n g) ≤ 71 * base L ^ 9 := by
  have h1 := one_le_power L 9
  have hb := base_pos L
  have hn' := to_base hn
  have hh := (height_poly hm hn hg).trans
    (Nat.mul_le_mul_left 10 (base_pow L (b := 9) (by decide)))
  have prod : (2*n + 1) * Grid.steps n (Grid.matrixHeight m n g) ≤ 60 * base L ^ 9 := by
    calc
      _ ≤ 3 * base L * (20 * base L ^ 8) :=
        Nat.mul_le_mul (by omega) (steps_poly hm hn hg)
      _ = _ := by ring
  unfold Grid.storedBits
  omega

theorem radius_poly (hm : m ≤ L) (hn : n ≤ L) :
    NetBounds.gridRadius m n (basisWire L) ≤ 74 * base L ^ 9 := by
  have h := stored_poly hm hn (le_refl (basisWire L))
  have hn' := (to_base hn).trans (le_power L (d := 9) (by decide))
  have h1 := one_le_power L 9
  change n + 2 + Grid.storedBits n (Grid.matrixHeight m n (basisWire L)) ≤ _
  omega

theorem movementHeight_poly (hm : m ≤ L) (hn : n ≤ L) :
    NetBounds.gridHeight m n (basisWire L) ≤ base L ^ 10 := by
  calc
    _ ≤ NetBounds.gridHeight L L (basisWire L) := by
      unfold NetBounds.gridHeight NetBounds.gridRadius
      dsimp only
      gcongr
    _ ≤ _ := by
      rw [basisWire_eq]
      unfold NetBounds.gridHeight NetBounds.gridRadius base
      dsimp only
      ring_nf
      omega

theorem movementTape_poly (hm : m ≤ L) (hn : n ≤ L) :
    NetBounds.tapeBits n (NetBounds.gridHeight m n (basisWire L)) ≤ 39 * base L ^ 11 := by
  have hh := movementHeight_poly hm hn
  have h1 := one_le_power L 10
  have h2 := base_pow L (a := 10) (b := 11) (by decide)
  have product : n * (NetBounds.gridHeight m n (basisWire L) + 17) ≤ 18 * base L ^ 11 := by
    calc
      _ ≤ base L * (18 * base L ^ 10) := Nat.mul_le_mul (to_base hn) (by omega)
      _ = _ := by ring
  unfold NetBounds.tapeBits
  omega

theorem movementBits_poly (hm : m ≤ L) (hn : n ≤ L) :
    NetBounds.gridBits m n (basisWire L) ≤ 5184 * base L ^ 40 := by
  have hh := movementHeight_poly hm hn
  have hf : basisWire L ≤ base L ^ 10 := base_pow L (by decide)
  have h1 := one_le_power L 10
  rw [NetBounds.gridBits, NetBounds.replyBits_eq]
  calc
    _ ≤ 64 * (3 * base L ^ 10)^4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 5184 * base L ^ 40 := by rw [mul_pow, ← pow_mul, ← mul_assoc]; rfl

theorem movementWire_poly (hm : m ≤ L) (hn : n ≤ L) :
    NetBounds.gridWireBits m n (basisWire L) ≤ W L := by
  have hm' := to_base hm
  have hn' := to_base hn
  have hb := base_pos L
  have h1 := one_le_power L 40
  have hw := movementBits_poly hm hn
  unfold NetBounds.gridWireBits
  calc
    _ ≤ 3 * base L * (20740 * base L ^ 40) := Nat.mul_le_mul (by omega) (by omega)
    _ = (3 * 20740) * base L ^ 41 := by rw [mul_mul_mul_comm, ← pow_succ']
    _ ≤ _ := power_le_W L (by decide) (by decide)

#print axioms basisWire_eq
#print axioms le_power
#print axioms one_le_power
#print axioms to_base
#print axioms height_poly
#print axioms steps_poly
#print axioms stored_poly
#print axioms radius_poly
#print axioms movementHeight_poly
#print axioms movementTape_poly
#print axioms movementBits_poly
#print axioms movementWire_poly

end CVPRelease.InputBounds
