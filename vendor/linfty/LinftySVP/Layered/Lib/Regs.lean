module

public import LinftySVP.Layered.Lib.Arrays

@[expose] public section


/-! Register footprints, updates, and register-level primitive rules. -/

noncomputable section
namespace LinftySVP.Layered
open Algorithm Structured Constructors.Resources

theorem cast_bits_le {n top : ℕ} (h : n ≤ top) : bits (n : ℤ) ≤ addressBits top :=
  Nat.size_le_size h

theorem address_bound (top L : ℕ) : top ≤ 2 ^ addressBits (max top L) :=
  (le_max_left top L).trans (Nat.size_le.mp (le_refl (addressBits (max top L)))).le

theorem nonneg_bits_le {z : ℤ} {cap : ℕ} (lo : 0 ≤ z) (hi : z ≤ cap) :
    bits z ≤ addressBits cap := by
  apply Nat.size_le_size
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, abs_of_nonneg lo]
  exact hi

theorem slice_regs {V : Type} {bank : Named.Allocation V} {base : ℕ} {holes : Finset ℕ}
    {v : V → ℤ} {m : Memory}
    (hv : ∀ r, bank.address base r ∉ holes → m (bank.address base r) = v r) :
    RegsExcept bank base holes v (Heap.slice (insert (bank.limit base) (bank.cells base \ holes)) m) := by
  refine ⟨⟨m,rfl⟩,fun r hr => ?_⟩
  simp [Heap.slice,bank.address_mem,hr,hv r hr]

end LinftySVP.Layered
