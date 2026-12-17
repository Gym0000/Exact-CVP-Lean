import ExactCVP.ReleaseParseText

/-!
# Exact exit offsets and the shared count text

At a clean exit the test, transfer, flag and jump take five instructions.
On failure the test, initialization, last guard, transfer and flag take
nine, in addition to ten for each affordable unary one. Both paths enter
the same two instructions for the count.
-/

namespace CVPRelease.Parse

open LinftySVP.Algorithm (Memory Program)
open LinftySVP.Algorithm.Structured (At fragment)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib.Compose
open CVPBase CVPBase.Encoding
open CVPBase.IntegerStream (Placed Stable Slice)
open Pilot.Relay (lower)

variable {P : Program} {e a stop w d : ℕ} {tail : List Bool} {m : Memory}

/-- Offset of the shared count block from the test of a terminal suffix. -/
def exitSteps (tail : List Bool) : ℕ :=
  if tail.isEmpty then 5 else 9 + 10 * (tail.length / 2)

theorem count_at (place : At P e (code e)) :
    At P (e + 44) (fragment ctl (lowered Input.countText) (e + 44)) := by
  intro i hi
  change i < 2 at hi
  rw [Nat.add_assoc]
  refine (place (44 + i) (by rw [code_length]; omega)).trans ?_
  interval_cases i <;> rfl

/-- Reuse the real count block at its shorter offset in this image.
Its two initial scratch words need no width or value assumption. -/
theorem count_block (out : m 7 = ↑d) (lo : 30 ≤ d) :
    Block (window d 0) Input.countOps m Input.countWrites := by
  let w := window d 0
  have room : 30 ≤ w.hi := lo
  have cursor : LinftySVP.Algorithm.addressBits d ≤ (w.env 0).width :=
    address_word (w := w) le_rfl
  have base : LinftySVP.Algorithm.bits 30 ≤ (w.env 0).width := address_word room
  apply block_proof
  · change safeBlock w Input.countOps m
    simp [Input.countOps, safeBlock, safeOp, LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.instruction, LinftySVP.Algorithm.Structured.Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, out]
    (repeat' apply And.intro) <;> omega
  · simp [Input.countOps, writesIn, Input.countWrites,
      LinftySVP.Algorithm.Structured.Named.Op.lower,
      LinftySVP.Algorithm.Structured.Op.writeAddress]

/-- The live path up to, but excluding, the count. The partial suffix is
handled using the same real guard and unary loop as the stream code. -/
theorem to_count (h : Placed (lower P) e stop w) (st : Stable stop d m)
    (lo : 12 ≤ a) (ptr : m 1 = ↑a) (endPos : a + tail.length = stop)
    (raw : Slice m a tail) (ending : tail = [] ∨ Truncated tail) :
    ∃ r, RAM.Path (lower P) 12 (IntegerStream.rate w) (e + 3) m (e + 44) r (exitSteps tail) ∧
      r 7 = ↑d := by
  obtain ⟨u, test, stable, cur⟩ := IntegerStream.test h st ptr (by omega)
  rcases ending with rfl | bad
  · have eq : a = stop := by simpa using endPos
    rw [ite_eq_right (by omega : ¬ a < stop)] at test
    have yes : RAM.Path (lower P) 12 (IntegerStream.rate w) (e + 41) u (e + 42)
        (u.update 9 1) 1 := by
      refine .one (h.fetch 41 (.const 9 1) rfl) rfl rfl ?_
      change 6 ≤ 32 + 16 * w
      omega
    have first := (test.seq (h.jump 5 41 rfl (by decide) stable.one)).seq yes
    have after := stable.update 9 1 (by decide)
    exact ⟨_, first.seq (h.jump 42 44 rfl (by decide) after.one), after.out⟩
  · obtain ⟨ne, k, rest, eq, left, right⟩ := bad
    have len : tail.length = k + rest.length := by
      rw [eq, List.length_append, List.length_replicate]
    have pos := List.length_pos_iff.mpr ne
    rw [ite_eq_left (by omega : a < stop)] at test
    have input := raw.keep test lo
    rw [eq] at input
    obtain ⟨v, read, scan⟩ := IntegerStream.ones h stable cur lo k (by omega) input.ones
    obtain ⟨q, guard, reject⟩ := IntegerStream.guard h scan (by omega) (by omega)
    rw [ite_eq_right (by omega : ¬ a + k + k + 1 < stop)] at guard
    have skip := h.jump 11 43 rfl (by decide) reject.one
    have no : RAM.Path (lower P) 12 (IntegerStream.rate w) (e + 43) q (e + 44)
        (q.update 9 0) 1 := by
      refine .one (h.fetch 43 (.const 9 0) rfl) rfl rfl ?_
      change 5 ≤ 32 + 16 * w
      omega
    have count : exitSteps tail = 2 + (1 + 10 * k) + 4 + 1 + 1 := by
      simp [exitSteps, ne]
      omega
    rw [count]
    exact ⟨_, (((test.seq read).seq guard).seq skip).seq no,
      (reject.toStable.update 9 0 (by decide)).out⟩

end CVPRelease.Parse

#print axioms CVPRelease.Parse.count_block
#print axioms CVPRelease.Parse.to_count
