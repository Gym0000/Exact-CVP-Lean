import ExactCVP.ReleaseMatVecPlaced

/-! # Log-cost bounds independent of unused width in the caller's window -/

namespace CVPRelease.MatVec

open LinftySVP.Algorithm (bits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge
open scoped Matrix
open GDD.External.SD16
open NetTape (Call Plan)

open LinftySVP.Algorithm (addressBits)

variable {W : Window} {p q r m n w L : ℕ} {a : ℤ} {ok : Bool}
  {D : Mat m n} {x : Vec n} {P : Program} {t : State}

/-- Use exactly three payload bits per input magnitude bit. The address
part of the envelope covers the remaining dimension bits and control words. -/
def pricedWindow (W : Window) (w : ℕ) : Window := { W with width := 3*w }

theorem reprice (lay : Layout W p q r m n) (w : ℕ) :
    Layout (pricedWindow W w) p q r m n :=
  ⟨lay.matrixHigh, lay.vectorHigh, lay.outputHigh, lay.matrixEnd, lay.vectorEnd,
    lay.outputEnd, lay.matrixFree, lay.vectorFree⟩

def bitCost (hi L w k : ℕ) : ℕ :=
  let A := addressBits (max hi L)
  (1 + 3*A + (3*w + A + 3)^2) * k

theorem bitCost_eq (W : Window) (L w k : ℕ) :
    (pricedWindow W w).unit L * k = bitCost W.hi L w k := by
  rw [price_eq]
  rfl

theorem raw_bit_cost (lay : Layout W p q r m n) (args : Args p q r m n a ok t.mem)
    (input : ok = true → Inputs p q w D x t.mem) (ha : bits a ≤ w)
    (live : t.halted = false) (code : At P t.pc (rawProgram t.pc)) (limit : t.pc + 31 ≤ L) :
    ∃ z, Returned (pricedWindow W w) L P t z p q r n 31 (count ok m n) (outWidth w n)
        (answer ok a D x) ∧
      z.time ≤ t.time + bitCost W.hi L w (count ok m n) ∧
      z.time ≤ t.time + bitCost W.hi L w (15*(1+m*(n+1))) := by
  obtain ⟨z, ret, time, _⟩ := raw_placed (reprice lay w) args input ha le_rfl live code limit
  exact ⟨z, ret, ret.charged, time⟩

theorem finish_bit_cost {plan : Plan m n} {reply : Option (Vec n)}
    (lay : Layout W p q r n n) (h : FinishInput p q r w plan reply t.mem)
    (live : t.halted = false) (code : At P t.pc (decodeProgram t.pc)) (limit : t.pc + 96 ≤ L) :
    ∃ z k, Returned (pricedWindow W w) L P t z p q r n 96 k (outWidth w n) (plan.finish reply) ∧
      k ≤ 10*n*n + 66*n + 35 + 24*w + 12*n.size ∧
      z.time ≤ t.time + bitCost W.hi L w (decodeTicks n w) := by
  obtain ⟨z, k, ret, cost, time⟩ := finish_placed (reprice lay w) h le_rfl live code limit
  exact ⟨z, k, ret, cost.trans_eq (decode_rate n w), time⟩

#print axioms raw_bit_cost
#print axioms finish_bit_cost

end CVPRelease.MatVec
