import ExactCVP.Base

/-! Big-endian arithmetic for the tagged-bit reader. -/

namespace CVPRelease.Draw

open LinftySVP.Algorithm Pilot.B

/-- A new cell is the least significant bit of the enlarged prefix. -/
theorem pack_snoc (xs : List Bool) (b : Bool) :
    pack (xs ++ [b]) = 2 * pack xs + b.toNat := by
  simp [pack, List.foldl_append]

theorem pack_lt (xs : List Bool) : pack xs < 2 ^ xs.length := by
  induction xs using List.reverseRecOn with
  | nil => decide
  | append_singleton xs b ih =>
    rw [pack_snoc, List.length_append, List.length_singleton, pow_succ]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- This bound is independent of the size of the machine's address range. -/
theorem pack_bits (xs : List Bool) : bits (pack xs : ℤ) ≤ xs.length :=
  Nat.size_le.mpr (pack_lt xs)

/-- The scalar to pass to a ticket consumer. -/
def ticket {N : ℕ} (x : Fin N → Bool) : Fin (2 ^ N) :=
  ⟨pack (List.ofFn x), by simpa using pack_lt (List.ofFn x)⟩

theorem pack_take_succ {xs : List Bool} {i : ℕ} (hi : i < xs.length) :
    pack (xs.take (i + 1)) = 2 * pack (xs.take i) + xs[i].toNat := by
  rw [List.take_succ_eq_append_getElem hi, pack_snoc]

private theorem split_last {a b : ℕ} {x y : Bool}
    (h : 2 * a + x.toNat = 2 * b + y.toNat) : a = b ∧ x = y := by
  cases x <;> cases y <;> simp_all <;> omega

/-- Equal words of the same width have equal digits, including leading zeros. -/
theorem pack_ofFn_injective (N : ℕ) :
    Function.Injective (fun x : Fin N → Bool => pack (List.ofFn x)) := by
  induction N with
  | zero =>
    intro x y _
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    intro x y h
    change pack (List.ofFn x) = pack (List.ofFn y) at h
    rw [List.ofFn_succ' x, List.ofFn_succ' y, List.concat_eq_append,
      List.concat_eq_append, pack_snoc, pack_snoc] at h
    obtain ⟨hp, hl⟩ := split_last h
    have first : (fun i : Fin n => x i.castSucc) = fun i => y i.castSucc := ih hp
    funext i
    exact Fin.lastCases (motive := fun j => x j = y j) hl (congrFun first) i

theorem ticket_bijective (N : ℕ) : Function.Bijective (@ticket N) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨fun _ _ h => pack_ofFn_injective N (congrArg Fin.val h),
    by simp⟩

/-- Every scalar has a unique preimage, even for the zero-bit word. -/
noncomputable def ticketEquiv (N : ℕ) : (Fin N → Bool) ≃ Fin (2 ^ N) :=
  Equiv.ofBijective ticket (ticket_bijective N)

end CVPRelease.Draw
