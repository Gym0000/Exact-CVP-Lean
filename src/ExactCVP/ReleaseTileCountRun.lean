import ExactCVP.ReleaseTileCountSteps

/-! # Suffix invariant, returning loop, and final indirect store -/

namespace CVPRelease.TileCount

open CVP.BlockSearch BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {w : Window} {n v b base p t : ℕ} {xs : Rows} {m : Memory} {d : Request}

/-- The memory describes just the unread suffix. The sum of its value
and the running total is invariant across one iteration and the back edge. -/
def Remaining (w : Window) (b n v target j : ℕ) (m : Memory) : Prop :=
  ∃ (cursor acc : ℕ) (ys : Rows), ys.length = j ∧ Source w b cursor ys ∧
    WordsAt m cursor (encodeRows ys) ∧ Live n v cursor j acc m ∧
    acc + total n v ys = target

theorem scan_run (r : Room w n (countBits b)) (hv : v < 2^b)
    (s : Source w b base xs) (data : WordsAt m base (encodeRows xs))
    (live : Live n v base xs.length 0 m) :
    Runs w scan m (xs.length * (12+3) + 3) scratch
      (fun u => u 26 = (total n v xs : ℤ)) := by
  have bound := total_lt n hv s.toFields
  apply Runs.whilePos (I := Remaining w b n v (total n v xs)) (ticks := 12)
    r.bank scratch_ctl ⟨base, 0, xs, rfl, s, data, live, zero_add _⟩
  · rintro j a ⟨cursor, acc, ys, len, src, _, state, _⟩
    change (0 < a 25 ↔ j ≠ 0) ∧ bits (a 25) ≤ _
    rw [state.todo, ← len]
    exact ⟨by omega, r.data (extend_field src.length)⟩
  · rintro j a ⟨cursor, acc, ys, len, src, words, state, eq⟩
    cases ys with
    | nil => simp at len
    | cons row ys =>
      obtain ⟨x,y⟩ := row
      rw [List.length_cons, Nat.succ.injEq] at len
      subst j
      have small : acc < 2^countBits b := by omega
      apply (body_run r hv src words state small).result
      intro u fr next
      refine ⟨cursor+2, acc + volume n v (x,y), ys, rfl, src.tail, ?_, next.control, ?_⟩
      · change WordsAt a cursor ((x : ℤ) :: (y : ℤ) :: encodeRows ys) at words
        rw [wordsAt_cons, wordsAt_cons] at words
        exact src.tail.frame words.2.2 ((fr.update scratch_ctl 1).mono scratch_sub)
      · rw [Nat.add_assoc, ← total_cons, eq]
  · rintro a ⟨cursor, acc, ys, len, _, _, state, eq⟩
    obtain rfl := List.length_eq_zero_iff.mp len
    change acc + 0 = total n v xs at eq
    rw [Nat.add_zero] at eq
    rw [← eq]
    exact state.control.sum

/-- No output word is touched by this part of the program. -/
theorem compute_run (r : Room w n (countBits b)) (hv : v < 2^b)
    (rank : m 200 = (n : ℤ)) (depth : m 204 = (v : ℤ)) (s : Stream w b m p base xs) :
    Runs w compute m (2 + (1 + (n / 10 * 6 + 3) + (7 + (xs.length * (12+3) + 3))))
      scratch (fun u => u 26 = (total n v xs : ℤ)) := by
  apply (exponent_run r rank).seq_same
  intro a fa exponent
  apply (side_run r exponent).seq_same
  intro u fu power
  have fr := fa.trans fu
  have su := s.frame (fr.mono scratch_sub)
  have vu := (fr 204 (by rw [mem_scratch]; omega)).trans depth
  apply (prepare_run r hv vu su power).seq_same
  intro z fz state
  exact scan_run r hv su.toSource (su.toSource.frame su.data (fz.mono scratch_sub)) state

theorem store_run (r : Room w n (countBits b)) (hp : 256 < p) (low : p < w.hi)
    (ptr : m 206 = (p : ℤ)) (value : m 26 = (t : ℤ)) (small : t < 2^countBits b) :
    Runs w (.atom (.store r[206] r[26])) m 1 {p}
      (fun u => Measured w (countBits b) u p t) := by
  have hi := r.bank
  have wp : addressBits p ≤ (w.env 0).width := address_word low.le
  have wt : bits (m 26) ≤ (w.env 0).width := value ▸ r.data small
  apply Runs.atom
  · simp [Named.Op.lower]
  · simp [safeOp, Named.Op.lower, Op.instruction, memoryAddresses, operands, ptr, wp, wt, low]
    omega
  · simp [Named.Op.lower, Op.writeAddress, ptr]
  · refine ⟨⟨?_, ?_⟩, hp, low, small⟩ <;>
      simp [Named.Op.lower, Op.eval, ptr, value, Finsupp.update_apply, show 206 ≠ p by omega]

/-- Standalone result. Of the request fields only n and v are consumed.
No premise concerns the original contents of an output or temporary cell. -/
theorem counter_run (r : Room w n (countBits b)) (hv : v < 2^b)
    (rank : m 200 = (n : ℤ)) (depth : m 204 = (v : ℤ)) (s : Stream w b m p base xs) :
    Runs w counter m (fuel n xs.length) (footprint p)
      (fun u => Measured w (countBits b) u p (total n v xs)) := by
  apply (compute_run r hv rank depth s).seq
  intro a fr value
  have ptr := (fr 206 (by rw [mem_scratch]; omega)).trans s.dest
  exact store_run r s.high s.low ptr value (total_lt n hv s.toFields)

/-- A successful first return remains ready for the second gate, including
the balance. The output equals the sum of actual schedule lengths. -/
theorem counter_schedules (r : Room w d.n (countBits b)) (hv : d.v < 2^b)
    (i : d.Ready m) (s : Stream w b m p base xs) :
    Runs w counter m (fuel d.n xs.length) (footprint p) (fun u =>
      d.Ready u ∧ Measured w (countBits b) u p (scheduleCount d.n d.v xs) ∧
      ∀ a, 200 ≤ a → a ≤ 212 → u a = m a) := by
  rw [← total_schedules]
  apply (counter_run r hv i.n i.v s).result
  intro u fr measured
  refine ⟨keep_ready i fr ?_, measured, fun a lo hi => fr a (bank_protected s.high lo hi)⟩
  apply Finset.disjoint_left.mpr
  intro a h ha
  simp only [kept, Finset.mem_union, mem_rg, Finset.mem_insert, Finset.mem_singleton] at ha
  exact bank_protected s.high (by omega) (by omega) h

#print axioms scan_run
#print axioms compute_run
#print axioms store_run
#print axioms counter_run
#print axioms counter_schedules

end CVPRelease.TileCount
