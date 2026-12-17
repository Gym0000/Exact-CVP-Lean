import ExactCVP.ReleaseStep
import ExactCVP.ReleaseAddress

/-!
# Block boundaries and embedding the fixed compiler output

The last boundary is the first address after the compiled list. A placement
constrains the instructions strictly before it and leaves the caller's
continuation unrestricted.
-/

namespace CVPRelease.Control
open LinftySVP.Algorithm Guest Simulation

variable {H G : Program} {base i j : ℕ}

theorem boundary_strictMono (base : ℕ) : StrictMono (boundary base) := by
  intro i j lt
  unfold boundary stride
  omega

theorem boundary_injective (base : ℕ) : Function.Injective (boundary base) :=
  (boundary_strictMono base).injective

theorem return_pc (base : ℕ) (G : Program) :
    boundary base G.length = base + (Compile.program base G).length := by
  rw [Compile.program_size]
  rfl

theorem boundary_lt_return_iff :
    boundary base i < boundary base G.length ↔ i < G.length :=
  (boundary_strictMono base).lt_iff_lt

/-- Every offset in a live block belongs to the emitted half-open interval. -/
theorem block_in_range (hi : i < G.length) {d : ℕ} (hd : d < stride) :
    base ≤ boundary base i + d ∧
      boundary base i + d < base + (Compile.program base G).length := by
  rw [← return_pc]
  unfold boundary stride at *
  omega

theorem boundary_in_range (base : ℕ) (hi : i < G.length) :
    base ≤ boundary base i ∧ boundary base i < boundary base G.length := by
  exact ⟨Nat.le_add_right .., boundary_lt_return_iff.mpr hi⟩

/-- A live guest index witnesses nonempty placement. The last emitted
instruction is present in the host, so the return PC is at most its length.
For empty code alone, `Placed` would say nothing about the base. -/
theorem placed_range (pl : Placed H base (Compile.program base G)) (hi : i < G.length) :
    base ≤ boundary base i ∧ boundary base i < boundary base G.length ∧
      boundary base G.length ≤ H.length := by
  obtain ⟨lo, lt⟩ := boundary_in_range base hi
  refine ⟨lo, lt, ?_⟩
  rw [return_pc] at lt ⊢
  have last : (Compile.program base G).length - 1 < (Compile.program base G).length := by omega
  have fetch := pl _ last
  rw [List.getElem?_eq_getElem last] at fetch
  have inHost := (List.getElem?_eq_some_iff.mp fetch).choose
  omega

theorem location_before_end (base : ℕ) (hi : i < G.length) :
    location base G i = boundary base i := by
  rw [location, Nat.min_eq_left hi.le]

theorem location_le_return (base : ℕ) (G : Program) (j : ℕ) :
    location base G j ≤ boundary base G.length :=
  (boundary_strictMono base).monotone (Nat.min_le_right ..)

theorem location_eq_return_iff :
    location base G j = boundary base G.length ↔ G.length ≤ j := by
  rw [location, (boundary_injective base).eq_iff]
  omega

/-- This also applies at the exact end and when the guest code is empty. -/
theorem jump_past_end (base : ℕ) (hj : G.length ≤ j) :
    location base G j = base + (Compile.program base G).length :=
  (location_eq_return_iff.mpr hj).trans (return_pc base G)

/-- The translated target has a bit width controlled by the actual return PC. -/
theorem location_bits_le (base : ℕ) (G : Program) (j : ℕ) :
    addressBits (location base G j) ≤ addressBits (boundary base G.length) :=
  Nat.size_le_size (location_le_return base G j)

/-- Compile at the length of an arbitrary caller prefix, with any continuation. -/
theorem program_placed (pre G post : Program) :
    Placed (pre ++ Compile.program pre.length G ++ post) pre.length
      (Compile.program pre.length G) := by
  intro i hi
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

/-- At the return point the host fetches the continuation's first instruction,
including a missing instruction for an empty continuation. -/
theorem return_fetch (pre G post : Program) :
    (pre ++ Compile.program pre.length G ++ post)[boundary pre.length G.length]? =
      post[0]? := by
  rw [return_pc, ← List.length_append, List.getElem?_append_right le_rfl, Nat.sub_self]

/-- Split a compiled block at the exact end of its body. -/
theorem block_parts {op : Instr} (pl : Placed H base (Compile.program base G))
    (fetch : G[i]? = some op) :
    let pc := boundary base i
    let code := Compile.body base G pc op
    Placed H pc code ∧ Placed H (pc + code.length)
      (List.replicate (stride - code.length) Compile.nop) := by
  have atBlock := Compile.here pl fetch
  unfold Compile.block Compile.fill at atBlock
  exact ⟨Compile.placed_left atBlock, Compile.placed_right atBlock⟩

/-- The target is absolute, including when the guest jumps to itself. -/
theorem jmpPos_layout {a : ℕ} (pl : Placed H base (Compile.program base G))
    (fetch : G[i]? = some (.jmpPos a j)) :
    Placed H (boundary base i) (Address.readDirect 226 a) ∧
    H[boundary base i + 3]? = some (.jmpPos 226 (location base G j)) ∧
    Placed H (boundary base i + 4) (List.replicate 12 Compile.nop) := by
  obtain ⟨body, pad⟩ := block_parts pl fetch
  change Placed H (boundary base i)
    (Compile.operand 226 a ++ [.jmpPos 226 (location base G j)]) at body
  exact ⟨Compile.placed_left body, Compile.placed_right body 0 (by simp), pad⟩

theorem halt_layout (pl : Placed H base (Compile.program base G))
    (fetch : G[i]? = some .halt) :
    H[boundary base i]? = some (.jmpPos 222 (boundary base G.length)) :=
  (block_parts pl fetch).1 0 (by change 0 < 1; decide)

end CVPRelease.Control
