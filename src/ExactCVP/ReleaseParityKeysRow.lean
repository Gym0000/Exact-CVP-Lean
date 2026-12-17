import ExactCVP.ReleaseParityKeysCode

/-! # The signed digit loop and its physical load trace -/

namespace CVPRelease.ParityKeys

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open StableLast (Area)
open Edge (RowAt TableAt Fits FitsTable ExactRun Log loopLog loopLog_length Observed)
open ScoreRAM (Traced)
open WinnerRAM (Bases)
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU, bits → bitCount,
  addressBits → addrBits, run → execute
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

open Edge (edgeWrites mem_edgeWrites Live)
open Chunks (blockLog indirect)

variable {W : Window} {s v : Mem} {p n j : ℕ} {x : Spec.Coeff n}

/-- The accumulator needs at most one bit per coordinate already processed. -/
theorem suffix_bits (x : Spec.Coeff n) (j : ℕ) : bitCount (suffix x j) ≤ n-j := by
  obtain ⟨lo, hi⟩ := suffix_range x j
  apply Nat.size_le.mpr
  change (suffix x j).natAbs < 2 ^ (n-j)
  omega

theorem key_bits (x : Spec.Coeff n) : bitCount (key x) ≤ n := suffix_bits x 0

theorem digit_bits (a : ℤ) : bitCount (a % 2) ≤ 1 := by
  apply Nat.size_le.mpr
  omega

/-- Only the row pointer, source, unit, countdown and partial key are live. -/
structure RowInv (p : ℕ) (x : Spec.Coeff n) (j : ℕ) (s : Mem) : Prop where
  ptr : s 27 = (p : ℤ)
  row : RowAt s p x
  live : Live s j (suffix x j)

theorem RowInv.move (h : RowInv p x j s) (high : 256 < p)
    (fr : SameOutside edgeWrites s v) {k : ℕ} (live : Live v k (suffix x k)) :
    RowInv p x k v := by
  refine ⟨(fr 27 (by decide)).trans h.ptr, fun i => ?_, live⟩
  exact (fr _ (by rw [mem_edgeWrites]; omega)).trans (h.row i)

theorem RowInv.control (h : RowInv p x j s) (high : 256 < p) :
    RowInv p x j (s.update ctl 1) := by
  apply h.move high ((SameOutside.refl edgeWrites s).update (by decide) 1)
  constructor <;> simp [Finsupp.update_apply, show ctl = 256 from rfl,
    h.live.one, h.live.count, h.live.acc]

/-- A single predecrement, an address addition and load, then four integer
instructions implementing the binary recurrence. All reads are width checked. -/
theorem digit_exact (i : Fin n) (lay : Area W p n) (h : RowInv p x (i.val+1) s)
    (fit : Fits (W.env 0).width x) (wide : n ≤ (W.env 0).width) :
    ∃ v, Traced W (block digitOps) s v 7 edgeWrites (digitLog p x i) ∧ RowInv p x i.val v := by
  have low := lay.high
  have high := lay.bound
  have wi : addrBits i.val ≤ (W.env 0).width := address_word (by omega)
  have wp : addrBits p ≤ (W.env 0).width := address_word (by omega)
  have wc : bitCount ((i.val : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have wa : bitCount ((p : ℤ)+i.val) ≤ (W.env 0).width := by
    rw [← Int.natCast_add]
    exact address_word (by omega)
  have one : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have two : bitCount (2 : ℤ) ≤ (W.env 0).width := address_word (i := 2) (by omega)
  have prev := suffix_bits x (i.val+1)
  have dbl := bits_add_bound _ _ prev prev
  have digit := digit_bits (x i)
  have coord := fit i
  have eff : ((p : ℤ)+i.val).toNat = p+i.val := by omega
  have ne21 : p+i.val ≠ 21 := by omega
  have ne23 : p+i.val ≠ 23 := by omega
  have safe : safeBlock W digitOps s := by
    simp [digitOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, h.live.count, h.live.one, h.live.acc, h.ptr,
      eff, ne21, ne23, h.row i, wi, wp, wc, wa, one, two, coord]
    omega
  have writes : writesIn edgeWrites digitOps s := by
    simp [digitOps, writesIn, Named.Op.lower, opWrite, mem_edgeWrites]
  have path := ExactRun.ofBlock digitOps safe writes
  refine ⟨_, ⟨path, rfl, ?_⟩, h.move low path.frame ?_⟩
  · apply Observed.ops _ (by simp [digitOps, Named.Op.lower])
    simp [digitOps, digitLog, blockLog, Named.Op.lower, instr, evalOp, indirect,
      Finsupp.update_apply, h.live.count, h.live.one, h.ptr, eff, ne21, ne23, h.row i]
  · rw [suffix_step x i]
    constructor <;> simp [digitOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply,
      h.live.count, h.live.one, h.live.acc, h.ptr, eff, ne21, ne23, h.row i]

/-- Exact deterministic execution of the inner loop, also for the empty row. -/
theorem row_exact (lay : Area W p n) (dim : s 202 = (n : ℤ)) (ptr : s 27 = (p : ℤ))
    (row : RowAt s p x) (fit : Fits (W.env 0).width x) (wide : n ≤ (W.env 0).width) :
    ∃ v, Traced W rowText s v (rowTicks n) edgeWrites (rowLog p x) ∧ v 22 = key x := by
  have bounds : Edge.RowLayout W p p n := ⟨lay.high, lay.high, lay.bound, lay.bound⟩
  obtain ⟨a, init, live⟩ := Edge.zero_exact bounds dim
  have first : Traced W (block Edge.zeroOps) s a 3 edgeWrites [none, none, none] :=
    ⟨init, rfl, Observed.ops _ (by simp [Edge.zeroOps, Named.Op.lower]) rfl⟩
  have start : RowInv p x n a := by
    have := lay.high
    refine ⟨(init.frame 27 (by decide)).trans ptr, fun i => ?_, by rwa [suffix_start]⟩
    exact (init.frame _ (by rw [mem_edgeWrites]; omega)).trans (row i)
  obtain ⟨v, loop, done, _⟩ := Traced.countdown (reg := r[21]) (b := block digitOps)
    (I := RowInv p x) (k := 7) (f := digitLog p x) lay.room (by decide) lay.count
    (fun _ => rfl) (fun _ _ inv => inv.live.count) (fun _ _ inv => inv.control lay.high)
    (fun i _ inv => digit_exact i lay inv fit wide) start
  exact ⟨v, first.seq loop, done.live.acc⟩

#print axioms key_bits
#print axioms digit_bits
#print axioms RowInv.move
#print axioms RowInv.control
#print axioms suffix_bits
#print axioms digit_exact
#print axioms row_exact

end CVPRelease.ParityKeys
