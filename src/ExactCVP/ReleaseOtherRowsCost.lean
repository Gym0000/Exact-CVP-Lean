import ExactCVP.ReleaseOtherRowsRun

/-! # Price and placement of the same physical run -/

namespace CVPRelease.OtherRows

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)

variable {W : Window} {b : Bases} {s z : Memory} {v m n w : ℕ}
  {C : Twice.Cleared m n} {Y : IntTable v n} {h : Fin n → ℤ}

variable {P : Program} {t u : State} {H L : ℕ}

/-- This window needs no bound on the contents of unrelated addresses. -/
def window (H w : ℕ) : Window := ⟨258,H,3*(w+2),by decide⟩

def unitCost (H L w : ℕ) :=
  let A := (max H L).size
  1 + 3*A + (3*(w+2)+A+3)^2

def bitCost (H L v m n w : ℕ) :=
  unitCost H L w * (7 + v*(25 + 12*n + m*(10*n+27)))

theorem cost_eq (H L v m n w : ℕ) :
    (window H w).unit L * ticks v m n = bitCost H L v m n w := by
  rw [MatVec.price_eq, rate]
  rfl

theorem cost_le (H L v m n w : ℕ) :
    bitCost H L v m n w ≤ (v+1) * (unitCost H L w * (25 + 12*n + m*(10*n+27))) := by
  unfold bitCost
  rw [mul_left_comm (v+1), Nat.succ_mul v]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The deterministic state, charged time, prefix bounds, write frame and
access schedule all concern the same code at the caller's PC. -/
structure Execution (W : Window) (L : ℕ) (P : Program) (t u : State)
    (b : Bases) (C : Twice.Cleared m n) (Y : IntTable v n) (h : Fin n → ℤ) : Prop
    extends LabelMaterial.Returned W L P t u 76 (ticks v m n) (writes b v m n) where
  output : Result b C Y h u.mem
  outside : SameOutside (OtherRows.writes b v m n) t.mem u.mem
  trace : Chunks.Follows P t (schedule b C Y h)
  inputs : ∀ k ≤ ticks v m n, ∀ y ∈ (run P k t).support, Entry b C Y h y.mem
  preserved : ∀ k ≤ ticks v m n, ∀ y ∈ (run P k t).support, Preserved b v m n t.mem y.mem

theorem rows_placed (l : Layout W b v m n) (d : Entry b C Y h t.mem) (a : Bounds w C Y h)
    (wide : 3*(w+2) ≤ W.width) (live : t.halted = false)
    (code : At P t.pc (rowsProgram t.pc)) (limit : t.pc+76 ≤ L) :
    ∃ u, Execution W L P t u b C Y h := by
  obtain ⟨_, path, res, obs⟩ := rows_exact l d a wide
  obtain ⟨u, ret, out, fr⟩ := LabelMaterial.placed
    (post := fun z => Result b C Y h z ∧ SameOutside (writes b v m n) t.mem z)
    path ⟨res, path.frame⟩ live code limit
  exact ⟨u, ret, out, fr, obs P t rfl live code,
    fun k hk y hy => d.keep l (ret.frame k hk y hy),
    fun k hk y hy => preserved l (ret.frame k hk y hy)⟩

/-- The explicit log-cost price uses only the two address ceilings and
the maximum magnitude width of the four input buffers. -/
theorem rows_bit_cost (l : Layout (window H w) b v m n) (d : Entry b C Y h t.mem)
    (a : Bounds w C Y h) (live : t.halted = false)
    (code : At P t.pc (rowsProgram t.pc)) (limit : t.pc+76 ≤ L) :
    ∃ u, Execution (window H w) L P t u b C Y h ∧
      u.time ≤ t.time + bitCost H L v m n w ∧
      u.time ≤ t.time + (v+1) * (unitCost H L w * (25 + 12*n + m*(10*n+27))) := by
  obtain ⟨u, ex⟩ := rows_placed l d a le_rfl live code limit
  have price := ex.time
  rw [cost_eq] at price
  exact ⟨u, ex, price, price.trans (Nat.add_le_add_left (cost_le ..) _)⟩

#print axioms unitCost
#print axioms bitCost
#print axioms cost_eq
#print axioms cost_le
#print axioms rows_placed
#print axioms rows_bit_cost

end CVPRelease.OtherRows
