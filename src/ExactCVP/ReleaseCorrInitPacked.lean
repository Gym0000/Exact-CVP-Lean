import ExactCVP.ReleaseCorrInitReuse

/-!
# Realizability with arbitrary pre-existing workspace

This section constructs input witnesses for testing the programs. The
witness writes only the eight input ports and four input arrays. In
particular it leaves the entire header, score space, descriptor, fuel,
spill, candidate block, reserved zero row and earlier buffers arbitrary.
-/

namespace CVPRelease.CorrInit

open LinftySVP.Algorithm (Memory)
open LinftySVP.Algorithm.Structured (SameOutside)
open RSA.RAM.Lib (rg)
open RSA.RAM.Lib.Compose (mem_rg)
open Edge (RowAt)
open Correction (count)

variable {m n N : ℕ} {p : Config} {us : List (Fin n → ℤ)}

open CVPBase.Distance (clear denominator)

/-- A dense choice of input addresses, starting from any high base. -/
def packed (base cap m n N : ℕ) : Config :=
  let mat := base+N+10+N*n+n
  ⟨base, mat, mat+m*n, mat+m*n+m+n, cap⟩

structure Ordered (p : Config) (m n N : ℕ) : Prop where
  high : 258 ≤ p.base
  matrix : p.cp N n + n ≤ p.matrixBase
  target : p.matrixBase + m*n ≤ p.targetBase
  moves : p.targetBase + m ≤ p.up n

theorem packed_ordered {base : ℕ} (high : 258 ≤ base) (cap m n N : ℕ) :
    Ordered (packed base cap m n N) m n N := by
  refine ⟨high, le_rfl, le_rfl, ?_⟩
  simp [Config.up, packed]

theorem Ordered.space (h : Ordered p m n N) : Space p m n N := by
  obtain ⟨lo, mat, tar, up⟩ := h
  refine ⟨lo, mat, by omega, by omega, ?_, ?_⟩
  · intro i j
    have := Edge.flat_bound i j
    rw [mem_rg]
    omega
  · intro i
    rw [mem_rg]
    omega

private theorem supply (old : Memory) (dst : ℕ) (x : Fin n → ℤ) :
    ∃ a, RowAt a dst x ∧ SameOutside (rg dst n) old a := by
  let f (i : ℕ) := if h : dst ≤ i ∧ i < dst+n then x ⟨i-dst, by omega⟩ else old i
  have support (i : ℕ) (hi : f i ≠ 0) : i ∈ rg dst n ∪ old.support := by
    simp only [Finset.mem_union, mem_rg, Finsupp.mem_support_iff]
    by_cases h : dst ≤ i ∧ i < dst+n
    · exact .inl h
    · exact .inr (by simpa only [f, dite_eq_right h] using hi)
  refine ⟨Finsupp.onFinset _ f support, ?_, ?_⟩
  · intro i
    change f (dst+i.val) = x i
    simp [f, i.isLt]
  · intro i hi
    rw [mem_rg] at hi
    exact dite_eq_right hi

private theorem supply_table (old : Memory) (dst : ℕ) (A : Fin m → Fin n → ℤ) :
    ∃ a, Edge.TableAt a dst A ∧ SameOutside (rg dst (m*n)) old a := by
  obtain ⟨a, row, fr⟩ := supply old dst (fun i : Fin (m*n) => A i.divNat i.modNat)
  exact ⟨a, Edge.tableAt_iff_flat.mpr row, fr⟩

/-- No precondition is needed on the old sparse memory, even when all
read-only input arrays are empty or when there are no nonzero moves. -/
theorem exists_entry (order : Ordered p m n (count us)) (B : Matrix (Fin m) (Fin n) ℚ)
    (t : Fin m → ℚ) (c : Fin n → ℤ) (old : Memory) :
    ∃ a, Entry p B t c us a ∧ ∀ i, (i < 100 ∨ 108 ≤ i) →
      (i < p.cp (count us) n ∨ (p.up n ≤ i ∧ i < p.moveBase) ∨
        p.moveBase + us.length*n ≤ i) → a i = old i := by
  let N := count us
  let regs : Fin 8 → ℤ := ![↑m, ↑n, ↑p.base, ↑p.matrixBase, ↑p.targetBase, ↑p.moveBase,
    ↑us.length, ↑p.cap]
  let A := fun i j => clear (denominator B t) (B i j)
  let target := fun i => clear (denominator B t) (t i)
  obtain ⟨a, ports, sa⟩ := supply old 100 regs
  obtain ⟨b, current, sb⟩ := supply a (p.cp N n) c
  obtain ⟨d, matrix, sd⟩ := supply_table b p.matrixBase A
  obtain ⟨f, tgt, sf⟩ := supply d p.targetBase target
  obtain ⟨g, moves, sg⟩ := supply_table f p.moveBase us.get
  have bounds := order.space.bounds
  have mat := order.matrix
  have tar := order.target
  have endT := order.moves
  have port (i : Fin 8) : g (100+i.val) = regs i := by
    rw [sg _ (by rw [mem_rg]; omega), sf _ (by rw [mem_rg]; omega),
      sd _ (by rw [mem_rg]; omega), sb _ (by rw [mem_rg]; unfold N; omega), ports]
  refine ⟨g, ⟨⟨port 0, port 1, port 2, port 3, port 4, port 5, port 6, port 7⟩,
    order.space, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j
    have := Edge.flat_bound i j
    rw [sg _ (by rw [mem_rg]; omega), sf _ (by rw [mem_rg]; omega)]
    exact matrix i j
  · intro i
    rw [sg _ (by rw [mem_rg]; omega)]
    exact tgt i
  · intro i
    rw [sg _ (by rw [mem_rg]; omega), sf _ (by rw [mem_rg]; omega),
      sd _ (by rw [mem_rg]; omega)]
    exact current i
  · intro i x get
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp get
    exact moves ⟨i, hi⟩
  · intro i bank out
    rw [sg _ (by rw [mem_rg]; omega), sf _ (by rw [mem_rg]; omega),
      sd _ (by rw [mem_rg]; omega), sb _ (by rw [mem_rg]; unfold N; omega),
      sa _ (by rw [mem_rg]; omega)]

#print axioms packed_ordered
#print axioms exists_entry

end CVPRelease.CorrInit
