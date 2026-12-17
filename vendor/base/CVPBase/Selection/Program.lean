/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Selection.FirstMin
public import CVPBase.RAM.Path
public import CVPBase.RAM.Compat

/-!
# A relocatable first-minimum scan on signed scores

Input registers 0 and 1 hold the number of rows and the first score address.
Output registers 2 and 3 hold the winning score and its address. Registers
0 through 7 are private to the scan. Each score occupies one integer cell.
-/

@[expose] public section

namespace CVPBase.Selection.Program
open CVPMachine.Algorithm
open CVPBase.RAM

/-- The target of every branch is relative to the host's entry address.
The instruction at `entry + 15` belongs to the caller. -/
def code (entry : ℕ) : Program := [
  .const 6 1, .const 7 0, .load 2 1, .add 3 1 7,
  .sub 0 0 6, .jmpPos 0 (entry + 7), .jmpPos 6 (entry + 15),
  .add 1 1 6, .load 4 1, .sub 5 2 4, .jmpPos 5 (entry + 12),
  .jmpPos 6 (entry + 4),
  .add 2 4 7, .add 3 1 7, .jmpPos 6 (entry + 4)]

/-- Relocation preserves the size of the 15-instruction scan. -/
@[simp] theorem code_length (e : ℕ) : (code e).length = 15 := rfl

/-- Running this closed program returns a pointer and a score in registers. -/
def standalone : Program := code 0 ++ [.halt]

/-- Maximum cost of a step when every input, loop counter, data address
and code target uses at most `w` bits. A subtraction may use one extra bit. -/
def rate (w : ℕ) := 16 + 2 * w

/-- Caller supplies the host layout and a bound on branch-target lengths. -/
structure Placed (P : Program) (entry w : ℕ) : Prop where
  /-- The relocated code occurs in the host at the stated entry. -/
  atCode : Structured.At P entry (code entry)
  /-- All branch destinations, including the return, fit the width bound. -/
  target : (entry + 15).size ≤ w

/-- The record address in register 3 comes from an input position, not its score. -/
structure Winner (m : Memory) (base : ℕ) (p : ℕ × ℤ) : Prop where
  /-- Cell 2 holds the minimum score seen so far. -/
  score : m 2 = p.2
  /-- Cell 3 points to the earliest occurrence of that minimum. -/
  pointer : m 3 = ↑(base + p.1)

/-- Register invariant before decrementing the remaining count.
`pos` is the address of the score just visited. -/
structure Ready (m : Memory) (base pos left : ℕ) (p : ℕ × ℤ) : Prop
    extends Winner m base p where
  /-- The count includes the entry just visited, before the decrement. -/
  count : m 0 = ↑(left + 1)
  /-- Address of the last score read. -/
  cursor : m 1 = ↑pos
  /-- Positive constant for advancing pointers and unconditional jumps. -/
  one : m 6 = 1
  /-- Zero operand for copying scores and addresses. -/
  zero : m 7 = 0

/-- The supplied data region contains exactly the scores read at these offsets. -/
def ScoresAt (m : Memory) (a : ℕ) (xs : List ℤ) : Prop :=
  ∀ i x, xs[i]? = some x → m (a + i) = x

/-- The first score is stored at the base address. -/
theorem ScoresAt.head {m : Memory} {a : ℕ} {x : ℤ} {xs : List ℤ}
    (h : ScoresAt m a (x :: xs)) : m a = x := h 0 _ rfl

/-- Advancing the base by one gives the layout for the remaining scores. -/
theorem ScoresAt.tail {m : Memory} {a : ℕ} {x : ℤ} {xs : List ℤ}
    (h : ScoresAt m a (x :: xs)) : ScoresAt m (a + 1) xs := by
  intro i y hy
  rw [show a + 1 + i = a + (i + 1) by omega]
  exact h (i + 1) y hy

/-- A score prefix survives a call whose writes are all below the table.
The caller may use a different register count and instruction charge from the scan. -/
theorem ScoresAt.keep_of_path {m u : Memory} {a : ℕ} {xs : List ℤ} {P : Program}
    {e f k limit charge : ℕ} (h : ScoresAt m a xs) (ha : limit ≤ a)
    (trace : Path P limit charge e m f u k) : ScoresAt u a xs :=
  fun i x hi => (trace.frame (ha.trans (Nat.le_add_right a i))).trans (h i x hi)

/-- The scanned scores survive any path that only writes the reserved registers. -/
theorem ScoresAt.keep {m u : Memory} {a : ℕ} {xs : List ℤ} {P : Program}
    {e f k w : ℕ} (h : ScoresAt m a xs) (ha : 8 ≤ a)
    (trace : Path P 8 (rate w) e m f u k) : ScoresAt u a xs :=
  h.keep_of_path ha trace

/-- A signed comparison by subtraction needs at most one extra magnitude bit. -/
theorem bits_sub_le {x y : ℤ} {w : ℕ} (hx : bits x ≤ w) (hy : bits y ≤ w) :
    bits (x - y) ≤ w + 1 := by
  have h₁ : x.natAbs < 2 ^ w := Nat.size_le.mp hx
  have h₂ : y.natAbs < 2 ^ w := Nat.size_le.mp hy
  apply Nat.size_le.mpr
  rw [pow_succ]
  have := Int.natAbs_sub_le x y
  omega

/-- Every internal jump pays for its actual destination in the host. -/
theorem Placed.dest {P : Program} {e w : ℕ} (h : Placed P e w)
    (i : ℕ) (hi : i ≤ 15) : addressBits (e + i) ≤ w :=
  (Nat.size_le_size (Nat.add_le_add_left hi e)).trans h.target

end CVPBase.Selection.Program
