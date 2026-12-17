/-
Copyright (c) 2026 Yiming Gao and Honggang Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CVPBase.Encoding.Stream

/-!
# From raw tagged bits to a resident integer array

The two fragments share a single program, memory and execution clock.
The relocation buffer starts far enough above address 30 to leave room
for every decoded integer, even when all fields have empty magnitudes.
-/

@[expose] public section

namespace CVPBase.IntegerInput
open CVPMachine.Algorithm CVPBase.RAM CVPBase.Encoding

/-- A returning loader that begins on the original image of the input. -/
def code (e : ℕ) : Program := Relocate.code e ++ IntegerStream.code (e + 42)

/-- The same 88 instructions process any number of records. -/
@[simp] theorem code_length (e : ℕ) : (code e).length = 88 := rfl

/-- Uniform bound on executed instructions before returning to the caller. -/
def steps (n : ℕ) := 20 * n + 37

/-- A common charge for both stages. Only the local magnitude width k
appears outside the bit lengths of addresses. -/
def rate (e n k : ℕ) := 32 + 16 * ((e + 88).size + n.size + 6 + k)

/-- The actual output and restored input coexist, even for a truncated tail. -/
theorem fit (fs : List Signed) (tail : List Bool) :
    30 + fs.length ≤ Relocate.base (pack fs ++ tail).length - 1 := by
  have := count_le fs
  rw [List.length_append]
  unfold Relocate.base; omega

/-- Registers and memory returned to a caller before any later processing.
The status and count refer to the same execution that wrote the table. -/
structure Result (xs tail : List Bool) (zs : List ℤ) (m : Memory) : Prop where
  /-- The first unused output cell. -/
  next : m 7 = ↑(30 + zs.length)
  /-- Zero for truncation and one for clean completion. -/
  status : m 9 = if tail = [] then 1 else 0
  /-- The actual number of committed integers. -/
  count : m 11 = ↑zs.length
  /-- Integer cells in input order. -/
  table : IntegerStream.Stored 30 zs m
  /-- The protected length and tags, including any incomplete suffix. -/
  saved : Relocate.Saved xs m

/-- Observe the number of stored records and their contents, without
assuming a field count in the observation. -/
def observe (m : Memory) : List ℤ :=
  List.ofFn fun i : Fin (m 11).toNat => m (30 + i.val)

variable {P : Program} {e k : ℕ} {m : Memory} {zs : List ℤ}
  {fs : List Signed} {xs tail : List Bool}

/-- Reading the actual record count and integer cells recovers the complete prefix. -/
theorem Result.read (res : Result xs tail zs m) : observe m = zs := by
  apply List.ext_getElem
  · simp [observe, res.count]
  · intro j _ hj
    simp only [observe, List.getElem_ofFn]
    exact res.table _ _ (List.getElem?_eq_getElem hj)

private theorem charges (e n k : ℕ) :
    Relocate.rate (Relocate.width e n) ≤ rate e n k ∧
    IntegerStream.rate (IntegerStream.width (e + 42) (Relocate.base n + n) k) ≤ rate e n k := by
  have small := Relocate.width_le e n
  have pc := Nat.size_le_size (show e + 42 ≤ e + 88 by omega)
  have large := Relocate.width_le 0 n
  have addr := Nat.size_le_size (show Relocate.base n + n ≤ Relocate.limit n by
    unfold Relocate.limit; omega)
  unfold Relocate.width at large
  unfold Relocate.rate IntegerStream.rate IntegerStream.width rate
  rw [show e + 42 + 46 = e + 88 by omega]
  constructor <;> omega

/-- A placed loader, starting from the real tagged input. The host can
continue at the return position and use the resident table directly. -/
theorem path_run (place : Structured.At P e (code e))
    (wire : xs = pack fs ++ tail) (ending : tail = [] ∨ Truncated tail)
    (small : ∀ f ∈ fs, f.digits.length ≤ k) :
    ∃ r j, j ≤ steps xs.length ∧ Path P (Relocate.limit xs.length) (rate e xs.length k)
      e (loadBits xs) (e + 88) r j ∧ Result xs tail (fs.map Signed.integer) r := by
  obtain ⟨u, move, ptr, saved⟩ := Relocate.path_run place.left xs
  have input : IntegerStream.Slice u (Relocate.base xs.length) xs := by
    intro i hi
    exact saved.tag ⟨i, hi⟩
  have gap : 30 + fs.length ≤ Relocate.base xs.length - 1 := by rw [wire]; exact fit fs tail
  have room : 30 + fs.length ≤ Relocate.limit xs.length := by unfold Relocate.limit; omega
  obtain ⟨r, j, bound, parse, done, table, _⟩ := IntegerStream.path_run
    (e := e + 42) place.right ptr.ptr ptr.len input (by omega) wire ending small
  have price := charges e xs.length k
  have full := (move.mono_rate price.1).seq ((parse.mono_rate price.2).widen room)
  refine ⟨r, _, ?_, full, ⟨?_, done.flag, ?_, table, saved.keep gap parse⟩⟩
  · have := Relocate.steps_le xs.length
    unfold IntegerStream.steps at bound
    unfold steps; omega
  · rw [List.length_map]; exact done.out
  · simpa using done.count

/-- The canonical input determines the resident integers in order. -/
theorem load (place : Structured.At P e (code e)) (zs : List ℤ)
    (small : ∀ z ∈ zs, z.natAbs.size ≤ k) :
    ∃ r j, j ≤ steps (encode zs).length ∧
      Path P (Relocate.limit (encode zs).length) (rate e (encode zs).length k)
        e (loadBits (encode zs)) (e + 88) r j ∧ Result (encode zs) [] zs r := by
  have bound : ∀ f ∈ zs.map Signed.ofInt, f.digits.length ≤ k := by
    intro f hf
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hf
    simpa using small z hz
  simpa only [integers_ofInt] using path_run place (xs := encode zs)
    (by simp [encode]) (Or.inl rfl) bound

end CVPBase.IntegerInput
