import ExactCVP.ReleaseTinyChanged

/-!
# Tagged reply on the public wire

The input at this layer is a typed rectangular request. The output is a
list of bits. The statement about stored bits is conditional on a memory
representing that list.
-/

namespace CVPRelease.Tiny

open Spec CVPBase.Encoding

def digits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, n => if n = 0 then [] else decide (n % 2 = 1) :: digits k (n / 2)

theorem digits_eq (k n : ℕ) (h : n < 2^k) : digits k n = n.bits := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    rw [Nat.lt_one_iff.mp h, Nat.zero_bits]
    rfl
  | succ k ih =>
    rw [digits]
    by_cases hn : n = 0
    · rw [ite_eq_left hn, hn, Nat.zero_bits]
    rw [pow_succ] at h
    rw [ite_eq_right hn, ih _ (by omega)]
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with he | he
    · have e : n = 2 * (n / 2) := by omega
      conv_rhs => rw [e, Nat.bit0_bits _ (by omega)]
      rw [he]
      rfl
    · have e : n = 2 * (n / 2) + 1 := by omega
      conv_rhs => rw [e, Nat.bit1_bits]
      rw [he]
      rfl

def field (z : ℤ) : Signed :=
  ⟨(digits (z.natAbs.log2 + 1) z.natAbs).reverse, decide (z < 0)⟩

theorem field_eq : field = Signed.ofInt := by
  funext z
  rw [field, digits_eq _ _ Nat.lt_log2_self]
  rfl

variable {m n : ℕ} (B : Basis m n) (t : Fin m → ℚ)

/-- Encode a successful coefficient vector or the failure bit. -/
def reply : List Bool :=
  match solve B t with
  | none => [false]
  | some z => true :: pack ((List.ofFn z).map field)

theorem reply_success {z : Coeff n} (h : solve B t = some z) : reply B t = answer z := by
  rw [reply, h, field_eq]
  rfl

theorem reply_correct (hb : LinearIndependent ℚ B.col) :
    ∃ z, reply B t = answer z ∧ Nearest B t z := by
  obtain ⟨z, hz, near⟩ := solve_correct t hb
  exact ⟨z, reply_success B t hz, near⟩

theorem reply_zero (A : Basis m 0) : reply A t = [true] :=
  (reply_success A t (solve_zero t A)).trans (Wire.answer_zero _)

theorem reply_failure_iff : reply B t = [false] ↔ ¬LinearIndependent ℚ B.col := by
  rw [← solve_none_iff t, reply]
  cases solve B t <;> simp

theorem stored_reply {u : LinftySVP.Algorithm.Memory} (h : Stores u (reply B t))
    (hb : LinearIndependent ℚ B.col) :
    CVPOutput n u ∧ ¬ Stores u [false] ∧ ∃! z, Stores u (answer z) ∧ Nearest B t z := by
  obtain ⟨z,e,near⟩ := reply_correct B t hb
  rw [e] at h
  exact ⟨Or.inr ⟨z,h⟩, Wire.stores_answer_not_failure h, z, ⟨h,near⟩,
    fun _ hw => Wire.stores_answer_unique hw.1 h⟩

#print axioms reply
#print axioms reply_correct
#print axioms stored_reply

end CVPRelease.Tiny

