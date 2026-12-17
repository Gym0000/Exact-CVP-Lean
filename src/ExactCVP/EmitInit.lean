import ExactCVP.EmitLoop
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

namespace Emit

/-- Initialize all persistent registers from the caller's descriptors.
Inner-loop registers are assigned as each bucket and row is entered. -/
def initOps : Ops :=
  [.const r[32] 0, .const r[33] 1,
   .add r[20] r[213] r[32], .add r[29] r[204] r[32], .const r[30] 0,
   .add r[34] r[211] r[204], .add r[34] r[34] r[204],
   .add r[35] r[212] r[204], .add r[35] r[35] r[204]]

theorem init_run {w : Window} {m : Memory} {u h j C p : ℕ} {f g : Fin u → ℕ}
    (high : 256 < h) (sep : h+C+C+u ≤ j) (stopAt : j+C+C+u ≤ p) (endAt : p ≤ w.hi)
    (num : m 204 = (C : ℤ)) (left : m 211 = (h : ℤ))
    (right : m 212 = (j : ℤ)) (dst : m 213 = (p : ℤ))
    (sortedL : SortedAt m h C f) (sortedR : SortedAt m j C g) :
    Runs w (block initOps) m 9 (Finset.Ico 20 36)
      (fun z => z 20 = (p : ℤ) ∧ z 29 = (C : ℤ) ∧ z 30 = 0 ∧ Tables z h j C f g) := by
  have word1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (i := 1) (by omega)
  have wordH : addressBits h ≤ (w.env 0).width := address_word (i := h) (by omega)
  have wordJ : addressBits j ≤ (w.env 0).width := address_word (i := j) (by omega)
  have wordC : addressBits C ≤ (w.env 0).width := address_word (i := C) (by omega)
  have wordP : addressBits p ≤ (w.env 0).width := address_word endAt
  have wordL : bits ((h : ℤ)+C) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := h+C) (by omega)
  have wordR : bits ((j : ℤ)+C) ≤ (w.env 0).width := by
    simpa using address_word (w := w) (i := j+C) (by omega)
  have path : Runs w (block initOps) m 9 (Finset.Ico 20 36)
      (fun z => z 20 = (p : ℤ) ∧ z 29 = (C : ℤ) ∧ z 30 = 0 ∧ z 32 = 0 ∧ z 33 = 1 ∧
        z 34 = ((h+C+C : ℕ) : ℤ) ∧ z 35 = ((j+C+C : ℕ) : ℤ)) := by
    apply Runs.block
    · simp [initOps, safeBlock, safeOp, Named.Op.lower, Op.eval, Op.instruction,
        memoryAddresses, operands, Finsupp.update_apply, dst, left, right, num,
        word1, wordH, wordJ, wordC, wordP, wordL, wordR, show bits (0 : ℤ) = 0 from rfl]
      omega
    · simp [initOps, writesIn, Named.Op.lower, Op.writeAddress]
    · simp [initOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, dst, left, right, num]
  apply path.result
  rintro z fr ⟨ptr, cnt, idx, zero, one, l, r⟩
  exact ⟨ptr, cnt, idx, (fr 204 (by simp)).trans num, (fr 211 (by simp)).trans left,
    (fr 212 (by simp)).trans right, zero, one, l, r,
    sorted_preserved sortedL (fun i _ _ => fr i (by rw [Finset.mem_Ico]; omega)),
    sorted_preserved sortedR (fun i _ _ => fr i (by rw [Finset.mem_Ico]; omega))⟩

end Emit
end Pilot.B
