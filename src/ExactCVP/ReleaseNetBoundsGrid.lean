import ExactCVP.ReleaseNetBoundsSample

/-!
# Specializing the width polynomials to the actual grid

The grid uses log2 plus one, including for a zero numerator. The denominator
of the same entry pays for that bit. The maximum of an empty row or of
an empty family of rows is zero. No step divides by a dimension or by L.
-/

namespace CVPRelease.NetBounds

open Spec

/-- Substitution into the public matrix grid with a common field bound L. -/
def gridRadius (m n L : ℕ) : ℕ :=
  let b := 1 + m * (2 + n*L) + n + (2 + n + (m + L))
  n + 2 + (b + 1 + (2*n + 1) * (2*n*b))

/-- Public polynomial upper bound on the height used for every movement draw. -/
def gridHeight (m n L : ℕ) : ℕ := n * (L + gridRadius m n L + 2)

/-- One common width for the whole query, accepted reply, each signed word
of the pullback and each normalized field in the returned point. -/
def gridBits (m n L : ℕ) : ℕ := replyBits L (gridHeight m n L)

/-- Host tape length with each binary bin width bounded by its height. -/
def tapeBits (n H : ℕ) : ℕ := 2 * H + (H + 16) + n * (H + 17) + (H + 1)

variable {m n L H h : ℕ} {A : Basis m n}

private theorem maxOf_le {f : Fin n → ℕ} (hf : ∀ i, f i ≤ L) : Grid.maxOf f ≤ L := by
  have aux (xs : List ℕ) (hx : ∀ x ∈ xs, x ≤ L) : xs.foldr Nat.max 0 ≤ L := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons a xs ih =>
      exact max_le (hx a List.mem_cons_self) (ih fun x h => hx x (List.mem_cons_of_mem _ h))
  apply aux
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact hf i

theorem entryBits_le (hl : (svpBits A).length ≤ L) : Grid.entryBits A ≤ L := by
  apply maxOf_le
  intro i
  apply maxOf_le
  intro j
  have he := input_fields hl i j
  have hd := (Nat.log2_lt (A i j).den_pos.ne').mpr
    (Nat.size_le.mp (show (A i j).den.size ≤ L by omega))
  apply max_le _ hd
  by_cases h : (A i j).num.natAbs = 0
  · rw [h, show Nat.log2 0 = 0 by rfl]
    omega
  · exact (Nat.log2_lt h).mpr (Nat.size_le.mp (by omega))

theorem gridRadius_mono (m n : ℕ) : Monotone (gridRadius m n) := by
  intro a b hab
  unfold gridRadius
  dsimp only
  gcongr

theorem gridExponent_eq (A : Basis m n) :
    Moves.gridExponent A = gridRadius m n (Grid.entryBits A) := rfl

theorem gridExponent_le (hl : (svpBits A).length ≤ L) :
    Moves.gridExponent A ≤ gridRadius m n L :=
  gridRadius_mono m n (entryBits_le hl)

/-- Exact executable height, with the two different uses of bit length
separated. The grid uses the maximum field, the ball uses the whole wire. -/
theorem height_eq (A : Basis m n) :
    Moves.height A (Moves.gridExponent A) =
      n * ((svpBits A).length + gridRadius m n (Grid.entryBits A) + 2) :=
  Moves.height_eq A _

theorem height_le (hl : (svpBits A).length ≤ L) :
    Weak.height A (Moves.gridExponent A) ≤ gridHeight m n L :=
  Nat.mul_le_mul_left n (Nat.add_le_add_right (Nat.add_le_add hl (gridExponent_le hl)) 2)

theorem actual_height_le (hl : (svpBits A).length ≤ L) :
    Moves.height A (Moves.gridExponent A) ≤ gridHeight m n L :=
  (Moves.height_eq A _).le.trans (height_le hl)

theorem tape_le (n : ℕ) (hh : h ≤ H) : NetTape.length n h ≤ tapeBits n H := by
  have hw : Nat.clog 2 (h + 1) ≤ H :=
    Nat.clog_le_of_le_pow (hh.trans_lt Nat.lt_two_pow_self)
  rw [NetTape.length_eq, tapeBits]
  gcongr

theorem rank_le_gridHeight (m n L : ℕ) : n ≤ gridHeight m n L :=
  Nat.le_mul_of_pos_right _ (by omega)

/-- One quartic suffices even after the final scaling and conversion to
normalized rational coordinates. Valid at L = H = 0 as well. -/
theorem output_le_reply (L H : ℕ) : 1 + L + outputBits L H ≤ replyBits L H := by
  have h : L + H + 1 ≤ (L + H + 1)^4 := Nat.le_self_pow (by decide) _
  change L + H + 1 ≤ Nat.pow (L + H + 1) 4 at h
  unfold outputBits imageBits productBits replyBits
  omega

theorem query_le_reply (L H : ℕ) : queryBits L H ≤ replyBits L H := by
  rw [queryBits_eq, replyBits_eq]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))

theorem fallback_le_gridBits (m n L : ℕ) : 2*n + 1 ≤ gridBits m n L := by
  have hr := rank_le_gridHeight m n L
  have ho := output_le_reply L (gridHeight m n L)
  unfold outputBits imageBits productBits at ho
  unfold gridBits
  omega

theorem RequestBounds.grid_wire {c : NetTape.Call m n}
    (hc : RequestBounds c L (gridHeight m n L)) : (svpBits c.query).length ≤ gridBits m n L :=
  hc.wire.trans (query_le_reply ..)

theorem PointBounds.uniform {v : Coeff n} (hv : PointBounds A v L (outputBits L H)) :
    Words v (replyBits L H) ∧
    ∀ i, Fields (A.mulVec (fun j => (v j : ℚ)) i) (replyBits L H) (replyBits L H) := by
  have he := output_le_reply L H
  refine ⟨hv.words.mono (by omega), fun i =>
    ⟨(hv.coordinate i).1.trans he, (hv.coordinate i).2.trans (by omega)⟩⟩

/-- A CVP input provides another valid choice of L, even at zero rank. -/
theorem cvp_length (A : Basis m n) (t : Fin m → ℚ) :
    (svpBits A).length ≤ (cvpBits A t).length := by
  rw [Wire.cvpBits_length, Wire.svpBits_length]
  exact Nat.le_add_right ..

end CVPRelease.NetBounds
