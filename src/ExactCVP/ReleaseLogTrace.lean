import ExactCVP.ReleaseLogCost
import LinftySVP.Algorithm.LeafR03PhysicalVisitPrefixCore

/-!
# The six memory transitions of the raw log-write program

Each transition below specifies the actual opcode's deterministic effect,
cost and write target. In particular, neither store reads its destination.
-/

namespace CVPRelease.Log

open LinftySVP.Algorithm CVPRelease.Guest
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix

@[simp] theorem logWrite_length : logWrite.length = 6 := rfl

/-- The exact footprint includes two register cells and two heap cells. -/
def writes (F n a : ℕ) : Finset ℕ := {data F a, 225, slot F n, 221}

/-- Effective write addresses, retaining all three writes to register 225. -/
def targets (F n a : ℕ) : List ℕ := [data F a, 225, 225, 225, slot F n, 221]

@[simp] theorem targets_length (F n a : ℕ) : (targets F n a).length = 6 := rfl

theorem targets_mem {F n a d : ℕ} : d ∈ targets F n a ↔ d ∈ writes F n a := by
  simp [targets, writes]

/-- The final heap is precisely the guest write with two register updates. -/
noncomputable def finalMemory (F : ℕ) (xs : List ℕ) (m : Memory) (a : ℕ) (v : ℤ) : Memory :=
  ((appendWrite F xs m a v).update 225 (slot F xs.length)).update 221 (↑(xs.length + 1 : ℕ))

/-- Memory after each prefix. The three scratch values are the doubled
length, the corresponding even address, then its odd successor. -/
noncomputable def memoryAt (F : ℕ) (xs : List ℕ) (m : Memory) (a : ℕ) (v : ℤ) : ℕ → Memory
  | 0 => m
  | 1 => m.update (data F a) v
  | 2 => (m.update (data F a) v).update 225 (↑(2 * xs.length : ℕ))
  | 3 => (m.update (data F a) v).update 225 (data F xs.length)
  | 4 => (m.update (data F a) v).update 225 (slot F xs.length)
  | 5 => (appendWrite F xs m a v).update 225 (slot F xs.length)
  | _ => finalMemory F xs m a v

/-- A direct specification of one fall-through instruction in the old RAM. -/
structure StepSpec (i : Instr) (before after : Memory) (d c : ℕ) : Prop where
  exec : ∀ pc, i.exec pc before = (pc + 1, after)
  cost : i.cost before = c
  target : writeTarget before i = some d
  active : i ≠ .halt
  deterministic : ∀ r, i ≠ .randBit r

private theorem store_spec {m u : Memory} {p r d : ℕ} {z : ℤ}
    (ptr : m p = d) (src : m r = z) (post : m.update d z = u) :
    StepSpec (.store p r) m u d
      (1 + addressBits p + addressBits r + addressBits d + bits z) where
  exec pc := by simp only [FasterSVP.RAM.Instr.exec, ptr, src, Int.toNat_natCast, post]
  cost := by rw [FasterSVP.RAM.Instr.cost, ptr, src]; rfl
  target := by rw [writeTarget, ptr, Int.toNat_natCast]
  active := by intro h; cases h
  deterministic := by intro r h; cases h

private theorem add_spec {m u : Memory} {d l r x y : ℕ}
    (left : m l = x) (right : m r = y) (post : m.update d (↑(x + y : ℕ)) = u) :
    StepSpec (.add d l r) m u d
      (1 + addressBits d + addressBits l + addressBits r + addressBits x + addressBits y) where
  exec pc := by rw [FasterSVP.RAM.Instr.exec, left, right, ← Nat.cast_add, post]
  cost := by rw [FasterSVP.RAM.Instr.cost, left, right]; rfl
  target := rfl
  active := by intro h; cases h
  deterministic := by intro t h; cases h

variable {F a : ℕ} {xs : List ℕ} {m : Memory} {v : ℤ}

/-- The actual opcodes, evaluated in their own pre-step memories, have the
listed effects, effective targets and bit charges at all six offsets. -/
theorem instruction_spec (hF : 257 ≤ F) (regs : Regs F xs.length m)
    (ptr : m 223 = data F a) (value : m 224 = v) (k : ℕ) (hk : k < 6) :
    StepSpec logWrite[k] (memoryAt F xs m a v k) (memoryAt F xs m a v (k + 1))
      (targets F xs.length a)[k] (charges F xs.length a v)[k] := by
  obtain ⟨base, len, one⟩ := regs
  have hd (r : ℕ) (hr : r ≤ 225) : r ≠ data F a := by unfold data; omega
  have hs (r : ℕ) (hr : r ≤ 225) : r ≠ slot F xs.length := by unfold slot; omega
  interval_cases k
  · exact store_spec ptr value rfl
  · have read : memoryAt F xs m a v 1 221 = xs.length := by
      simp only [memoryAt, Finsupp.update_apply, ite_eq_right (hd 221 (by decide)), len]
    refine add_spec read read ?_
    rw [← two_mul]
    rfl
  · refine add_spec (x := 2 * xs.length) (y := F) ?_ ?_ ?_
    · simp only [memoryAt, Finsupp.update_apply, ite_true]
    · simp [memoryAt, Finsupp.update_apply, hd 220 (by decide), base]
    · rw [Nat.add_comm (2 * xs.length) F]
      exact Finsupp.update_idem ..
  · refine add_spec (x := data F xs.length) (y := 1) ?_ ?_ ?_
    · simp only [memoryAt, Finsupp.update_apply, ite_true]
    · simp [memoryAt, Finsupp.update_apply, hd 222 (by decide), one]
    · exact Finsupp.update_idem ..
  · refine store_spec (d := slot F xs.length) (z := ↑(data F a)) ?_ ?_ ?_
    · simp only [memoryAt, Finsupp.update_apply, ite_true]
    · simp [memoryAt, Finsupp.update_apply, hd 223 (by decide), ptr]
    · exact Finsupp.update_comm _ (hs 225 le_rfl) _ _
  · refine add_spec (x := xs.length) (y := 1) ?_ ?_ rfl
    · simp [memoryAt, appendWrite, Finsupp.update_apply, hd 221 (by decide),
        hs 221 (by decide), len]
    · simp [memoryAt, appendWrite, Finsupp.update_apply, hd 222 (by decide),
        hs 222 (by decide), one]

end CVPRelease.Log
