import ExactCVP.ReleaseScoreFoldOrient

/-! # Entry from physical registers and bounds from the original wire format -/

namespace CVPRelease.ScoreFold

open LinftySVP.Algorithm (Memory Program State bits run)
open LinftySVP.Algorithm.Structured (At fragment SameOutside testState testState_pc Op
  transfer transfer_mem transfer_pc run_transfer)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log rowView)
open ScoreRAM
open Spec (Basis Coeff)
open CVPBase.Distance (key squared denominator)

open Edge (RegionFits)

variable {m n w p q H L : ℕ} {W : Window} {s u y : Memory}
  {B : Basis m n} {t : Fin m → ℚ} {a c : Reply n} {x z : Row n}
variable {P : Program} {v b : State} {k : ℕ}

/-- The common input can use the upstream wire estimate directly. -/
theorem inputs_wire (k : ℕ) (xh : 258 ≤ p) (vh : 258 ≤ q)
    (xe : p+m*n ≤ W.hi) (ve : q+m ≤ W.hi)
    (rows : s 210 = (m : ℤ)) (cols : s 211 = (n : ℤ))
    (matrix : s 212 = (p : ℤ)) (target : s 213 = (q : ℤ))
    (xs : TableAt s p (clearedX B t)) (vs : RowAt s q (clearedV B t)) :
    Inputs W p q (wireWidth B t k) B t s :=
  ⟨xh, vh, xe, ve, rows, cols, matrix, target, xs, vs, (cleared_bits B t k).1,
    (cleared_bits B t k).2⟩

theorem Paid.wire_price {len ticks : ℕ} {F : Finset ℕ} {l : Log}
    (h : Paid H L (wireWidth B t k) m n P v b len ticks F l) :
    b.time ≤ v.time + (1 + 3*(max H L).size +
      (11*(Spec.cvpBits B t).length + 4*k + (max H L).size + 5 + 1)^2) * ticks := by
  apply h.time.trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_left
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (wire_word_bound B t k H L) 1) _

/-- Interpret one pair of registers. On a missing flag this view never
requires a conversion or a dereference of the pointer. -/
def decode (n : ℕ) (s : Memory) (f r : ℕ) : Reply n :=
  if 0 < s f then some ((s r).toNat, rowView s (s r).toNat n) else none

theorem decode_winner (n : ℕ) (s : Memory) : value (decode n s 216 217) = readWinner n s := by
  unfold decode readWinner
  split <;> rfl

/-- These tests constrain just the candidate flag and, if present, the
bounds of the resident row and its physical words. -/
structure CandidateABI (W : Window) (w n : ℕ) (s : Memory) : Prop where
  tag : s 215 = 0 ∨ s 215 = 1
  active : s 215 = 1 → 258 ≤ s 214 ∧ (s 214).toNat + n ≤ W.hi ∧
    RegionFits s (s 214).toNat n w

structure WinnerABI (W : Window) (w : ℕ) (B : Basis m n) (t : Fin m → ℚ) (s : Memory) : Prop where
  tag : s 216 = 0 ∨ s 216 = 1
  active : s 216 = 1 → 258 ≤ s 217 ∧ (s 217).toNat + n ≤ W.hi ∧
    s 218 = key B t (rowView s (s 217).toNat n) ∧ bits (s 218) ≤ scoreWidth w m n

theorem CandidateABI.view (h : CandidateABI W w n s) : Candidate W w (decode n s 215 214) s := by
  rcases h.tag with tag | tag
  · rw [decode, ite_eq_right (by omega)]
    exact Candidate.empty tag
  obtain ⟨hi, bound, fit⟩ := h.active tag
  rw [decode, ite_eq_left (by omega)]
  exact Candidate.present tag (by dsimp; omega) ⟨by dsimp; omega, bound, fun _ => rfl⟩
    (fun i => fit _ i.isLt)

theorem WinnerABI.view (h : WinnerABI W w B t s) : Winner W w B t (decode n s 216 217) s := by
  rcases h.tag with tag | tag
  · rw [decode, ite_eq_right (by omega)]
    exact Winner.empty tag
  obtain ⟨hi, bound, val, fit⟩ := h.active tag
  rw [decode, ite_eq_left (by omega)]
  refine ⟨Registers.present tag (by dsimp; omega) val, ?_⟩
  intro x e
  cases e
  rw [val] at fit
  exact ⟨⟨by dsimp; omega, bound, fun _ => rfl⟩, fit⟩

theorem Winner.abi (h : Winner W w B t a s) : WinnerABI W w B t s := by
  cases a with
  | none =>
    have tag : s 216 = 0 := h.tag
    exact ⟨.inl tag, fun bad => by omega⟩
  | some x =>
    obtain ⟨ptr, val⟩ := h.payload x rfl
    obtain ⟨loc, fit⟩ := h.valid x rfl
    have row : rowView s x.1 n = x.2 := funext loc.data
    refine ⟨.inr h.tag, fun _ => ?_⟩
    rw [ptr, Int.toNat_natCast, row, val]
    exact ⟨by exact_mod_cast loc.high, loc.finish, rfl, fit⟩

/-- Physical entry with no candidate vectors or previous keys supplied as
logical parameters. The returned cache meets the very same ABI. -/
theorem update_from_memory (h : Inputs (window H w m n) p q w B t v.mem)
    (old : WinnerABI (window H w m n) w B t v.mem)
    (cand : CandidateABI (window H w m n) w n v.mem)
    (live : v.halted = false) (code : At P v.pc (updateProgram v.pc)) (limit : v.pc+48 ≤ L) :
    let a := decode n v.mem 216 217
    let c := decode n v.mem 215 214
    ∃ b, Paid H L w m n P v b 48 (updateTicks m a c) updateWrites (updateLog p q B t a c) ∧
      Updated (window H w m n) p q w B t a c v.mem b.mem ∧
      WinnerABI (window H w m n) w B t b.mem ∧
      readWinner n b.mem = DenseCoeff.choose B t [readWinner n v.mem, value c] := by
  intro a c
  obtain ⟨b, paid, out⟩ := update_placed h old.view cand.view live code limit
  refine ⟨b, paid, out, out.winner.abi, ?_⟩
  have eq := best_choose B t [a,c]
  rw [bestRow, List.foldl_cons, advance_none, List.foldl_cons, List.foldl_nil] at eq
  rw [← decode_winner n v.mem]
  exact out.read.trans eq

#print axioms inputs_wire
#print axioms decode_winner
#print axioms CandidateABI.view
#print axioms WinnerABI.view
#print axioms Winner.abi
#print axioms Paid.wire_price
#print axioms update_from_memory

end CVPRelease.ScoreFold
