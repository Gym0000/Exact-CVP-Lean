import ExactCVP.ReleaseSafeStartTrace

/-!
# Source and destination invariants

No fact about a destination's old value occurs in the induction. The read
cursor and the store cursor range over disjoint intervals. The memory frame
also keeps all unconsumed data, even when it lies in the future register bank.
-/

namespace CVPRelease.SafeStart

open LinftySVP.Algorithm (Program State Memory Instr bits addressBits run loadBits init execute
  WellFormed space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (WordsAt PrefixIn rg)
open RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.Parameters (Schedule)
open Spec (Basis cvpBits)

variable {w : Window} {L i : ℕ} {zs : List ℤ} {u v : Memory}

/-- This applies to any priced list of integers that fits the relocation. -/
structure Fits (w : Window) (L : ℕ) (zs : List ℤ) : Prop where
  count : zs.length ≤ L
  room : F₀ L zs.length ≤ w.hi
  word : ∀ x ∈ zs, bits x ≤ w.width

theorem Fits.gap (h : Fits w L zs) : 30 + zs.length ≤ a L := by
  have := h.count
  unfold a
  omega

theorem Fits.high (h : Fits w L zs) : 258 ≤ w.hi :=
  (beyond L).1.trans ((Nat.le_add_right ..).trans h.room)

theorem Fits.keep (h : Fits w L zs) (fr : SameOutside (moveWrites L zs.length) u v)
    (src : WordsAt u 30 zs) : WordsAt v 30 zs := by
  intro j
  have := h.gap
  exact (fr _ (by rw [mem_moveWrites]; omega)).trans (src j)

theorem keep_counters {N : ℕ} (ct : Counters L u) (fr : SameOutside (moveWrites L N) u v) :
    Counters L v := by
  have := (beyond L).1
  exact ⟨(fr _ (by rw [mem_moveWrites]; omega)).trans ct.stop,
    (fr _ (by rw [mem_moveWrites]; omega)).trans ct.one⟩

/-- At the loop head and immediately after the final decrement. -/
structure Cursor (L : ℕ) (zs : List ℤ) (i : ℕ) (u : Memory) : Prop extends Counters L u where
  index : i ≤ zs.length
  src : WordsAt u 30 zs
  left : u 11 = ↑(zs.length - i)
  read : u 12 = ↑(30 + i : ℕ)
  base : u 13 = ↑(a L)
  dest : u 14 = ↑(a L + i)
  copied : ∀ j < i, u (a L + j) = u (30 + j)

theorem Cursor.table (h : Cursor L zs zs.length u) : WordsAt u (a L) zs :=
  fun j => (h.copied _ j.isLt).trans (h.src j)

theorem Cursor.guard (h : Cursor L zs i u) (fit : Fits w L zs) :
    bits (u 11) ≤ (w.env 0).width := by
  rw [h.left]
  have := fit.room
  unfold F₀ at this
  exact address_word (by omega)

theorem start_trace (fit : Fits w L zs) (ct : Counters L u)
    (src : WordsAt u 30 zs) (count : u 11 = ↑zs.length) :
    LowTrace w L zs.length startText u (evalBlock startOps u) 5 ∧
    Cursor L zs 0 (evalBlock startOps u) := by
  have hi := fit.high
  have stop : bits (↑(33 * L : ℕ) : ℤ) ≤ (w.env 0).width :=
    address_word (by have := fit.room; unfold F₀ a at this; omega)
  have small := address_word (w := w) (i := 30) (by omega)
  have wide := address_word (w := w) hi
  have ok : Checked w L zs.length startOps u := by
    simp [startOps, Checked, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
      LinftySVP.Algorithm.Structured.Op.eval, LinftySVP.Algorithm.Structured.Op.writeAddress,
      memoryAddresses, operands, Access, lowDirect, mem_moveWrites, Finsupp.update_apply, ct.stop]
    simp only [Nat.cast_mul, Nat.cast_ofNat] at stop small wide
    omega
  have path := checked_trace startOps ok
  refine ⟨path, keep_counters ct path.frame, Nat.zero_le _, fit.keep path.frame src,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp [startOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, count]
  · simp [startOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval, Finsupp.update_apply]
  · simp [startOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, ct.stop, a]
  · simp [startOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, ct.stop, a]
  · intro j hj
    omega

private theorem copy_checked (fit : Fits w L zs) (cur : Cursor L zs i u)
    (next : i < zs.length) : Checked w L zs.length copyOps u := by
  have hi := fit.high
  have far := (beyond L).1
  have gap := fit.gap
  have room := fit.room
  unfold F₀ at room
  have read : bits (↑(30 + i : ℕ) : ℤ) ≤ (w.env 0).width := address_word (by omega)
  have dest : bits (↑(a L + i) : ℤ) ≤ (w.env 0).width := address_word (by omega)
  have left : addressBits (zs.length - i) ≤ (w.env 0).width := address_word (by omega)
  have one := address_word (w := w) (i := 1) (by omega)
  have value : bits (u (30+i)) ≤ (w.env 0).width := by
    rw [wordsAt_get cur.src i next]
    exact data_word (fit.word _ (List.getElem_mem next))
  have n8 : 8 ≠ a L+i := by omega
  have n11 : 11 ≠ a L+i := by omega
  have n12 : 12 ≠ a L+i := by omega
  have n14 : 14 ≠ a L+i := by omega
  simp only [Nat.cast_add, Nat.cast_ofNat] at read dest
  change bits (1 : ℤ) ≤ (w.env 0).width at one
  simp [copyOps, Checked, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction,
    LinftySVP.Algorithm.Structured.Op.eval,
    LinftySVP.Algorithm.Structured.Op.writeAddress, memoryAddresses, operands, Access, lowDirect, mem_moveWrites,
    Finsupp.update_apply, cur.read, cur.dest, cur.left, cur.one, n8, n11, n12, n14,
    F₀, show ((30 : ℤ) + i).toNat = 30+i by omega,
    show ((a L : ℤ) + i).toNat = a L+i by omega]
  omega

/-- One real load and one real store, including the signed coefficient case. -/
theorem copy_trace (fit : Fits w L zs) (cur : Cursor L zs i u) (next : i < zs.length) :
    LowTrace w L zs.length copyText u (evalBlock copyOps u) 5 ∧
    Cursor L zs (i+1) (evalBlock copyOps u) := by
  have path := checked_trace copyOps (copy_checked fit cur next)
  have far := (beyond L).1
  have keep (j : ℕ) (hj : j < i) : evalBlock copyOps u (a L+j) = u (a L+j) := by
    simp [copyOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, cur.dest,
      show ((a L : ℤ) + i).toNat = a L+i by omega,
      show a L+j ≠ 11 by omega, show a L+j ≠ 12 by omega, show a L+j ≠ 14 by omega,
      show a L+j ≠ 15 by omega, hj.ne]
  have fr := path.frame
  refine ⟨path, keep_counters cur.toCounters fr, next, fit.keep fr cur.src,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp [copyOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, cur.dest,
      cur.left, cur.one, show ((a L : ℤ) + i).toNat = a L+i by omega,
      show 11 ≠ a L+i by omega, show 8 ≠ a L+i by omega]
    omega
  · simp [copyOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, cur.dest,
      cur.read, cur.one, show ((a L : ℤ) + i).toNat = a L+i by omega,
      show 12 ≠ a L+i by omega, show 8 ≠ a L+i by omega, add_assoc]
  · simp [copyOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, cur.dest,
      cur.base, show ((a L : ℤ) + i).toNat = a L+i by omega, show 13 ≠ a L+i by omega]
  · simp [copyOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
      Finsupp.update_apply, cur.dest,
      cur.one, show ((a L : ℤ) + i).toNat = a L+i by omega,
      show 14 ≠ a L+i by omega, show 8 ≠ a L+i by omega, add_assoc]
  · intro j hj
    have gap := fit.gap
    rw [fr (30+j) (by rw [mem_moveWrites]; omega)]
    rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with eq | earlier
    · subst j
      simp [copyOps, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval,
        Finsupp.update_apply, cur.dest,
        cur.read, show ((a L : ℤ) + i).toNat = a L+i by omega,
        show ((30 : ℤ) + i).toNat = 30+i by omega, show a L+i ≠ 11 by omega,
        show a L+i ≠ 12 by omega, show a L+i ≠ 14 by omega]
    · exact (keep j earlier).trans (cur.copied j earlier)

end CVPRelease.SafeStart

#print axioms CVPRelease.SafeStart.start_trace
#print axioms CVPRelease.SafeStart.copy_trace
#print axioms CVPRelease.SafeStart.Cursor.table
