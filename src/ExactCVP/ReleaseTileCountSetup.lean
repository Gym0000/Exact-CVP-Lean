import ExactCVP.ReleaseTileCountText

/-! # Exponentiation and initialization from the input bank -/

namespace CVPRelease.TileCount

open CVP.BlockSearch BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

/-- The accumulator holds the value of the consumed prefix, and the cursor
points to the first unread pair. The two temporary registers are unconstrained. -/
structure Live (n v cursor left acc : ℕ) (m : Memory) : Prop where
  one : m 20 = 1
  size : m 21 = (side n : ℤ)
  bias : m 22 = ((side n - 1 : ℕ) : ℤ)
  depth : m 23 = (blocks v (side n) : ℤ)
  ptr : m 24 = (cursor : ℤ)
  todo : m 25 = (left : ℤ)
  sum : m 26 = (acc : ℤ)

variable {w : Window} {b n v x p base j acc : ℕ} {m : Memory} {xs : Rows}

theorem Live.control (h : Live n v base j acc m) :
    Live n v base j acc (m.update ctl 1) := by
  constructor <;> simp [show ctl = 256 from rfl, Finsupp.update_apply,
    h.one, h.size, h.bias, h.depth, h.ptr, h.todo, h.sum]

theorem side_word (r : Room w n (countBits b)) : Word w (side n) :=
  r.pow (by omega : n / 10 ≤ n + countBits b + 9)

theorem bias_word (r : Room w n (countBits b)) : Word w (side n - 1) :=
  (side_word r).mono (Nat.sub_le ..)

theorem rounded_word (r : Room w n (countBits b)) (hx : x < 2^b) :
    Word w (blocks x (side n)) := (r.data (extend_field hx)).mono (blocks_le n x)

theorem numerator_word (r : Room w n (countBits b)) (hx : x < 2^b) :
    bits ((x : ℤ) + ((side n - 1 : ℕ) : ℤ)) ≤ (w.env 0).width := by
  rw [← Nat.cast_add]
  exact (r.pow (e := n+countBits b+1) (by omega)).mono (numerator_lt n hx).le

theorem exponent_run (r : Room w n (countBits b)) (rank : m 200 = (n : ℤ)) :
    Runs w (block exponentOps) m 2 scratch (fun u => u 20 = ((n / 10 : ℕ) : ℤ)) := by
  have hi := r.bank
  have ten : bits (10 : ℤ) ≤ (w.env 0).width := r.small (x := 10) (by decide)
  have wn : bits (m 200) ≤ (w.env 0).width := rank ▸ r.rank
  apply Runs.block
  · simp [exponentOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, ten, wn]
    omega
  · simp [exponentOps, writesIn, Named.Op.lower, Op.writeAddress, scratch]
  · simp [exponentOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, rank,
      Int.natCast_ediv]

/-- Use the supplied doubling loop with its real instruction and control costs. -/
theorem side_run (r : Room w n (countBits b)) (exponent : m 20 = ((n / 10 : ℕ) : ℤ)) :
    Runs w Setup.powText m (1 + (n / 10 * 6 + 3)) scratch (fun u => u 21 = (side n : ℤ)) := by
  have width : n + countBits b + 10 ≤ (w.env 0).width :=
    r.width.trans (by simp [Window.env]; omega)
  apply enlarge (Setup.pow_run r.bank (by omega) (by omega) exponent)
  simp [Setup.loopWrites, Finset.insert_subset_iff, scratch]

theorem prepare_run (r : Room w n (countBits b)) (hv : v < 2^b)
    (val : m 204 = (v : ℤ)) (s : Stream w b m p base xs) (pow : m 21 = (side n : ℤ)) :
    Runs w (block prepareOps) m 7 scratch (Live n v base xs.length 0) := by
  have hi := r.bank
  have bias : m 21 - 1 = ((side n - 1 : ℕ) : ℤ) := by
    rw [pow, Nat.cast_sub (side_pos n), Nat.cast_one]
  have one : bits (1 : ℤ) ≤ (w.env 0).width := r.small (x := 1) (by decide)
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have wt : bits (m 21) ≤ (w.env 0).width := pow ▸ side_word r
  have wb : bits (m 21 - 1) ≤ (w.env 0).width := bias ▸ bias_word r
  have wv : bits (m 204) ≤ (w.env 0).width := val ▸ r.data (extend_field hv)
  have wa : bits (m 204 + (m 21 - 1)) ≤ (w.env 0).width := by
    rw [val, bias]
    exact numerator_word r hv
  have wp : bits (m 207) ≤ (w.env 0).width := by
    rw [s.start]
    exact address_word (by have := s.stop; omega)
  have wg : bits (m 208) ≤ (w.env 0).width := s.groups ▸ r.data (extend_field s.length)
  apply Runs.block
  · simp [prepareOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, wt, wb, wv, wa, wp, wg, one, zero]
    omega
  · simp [prepareOps, writesIn, Named.Op.lower, Op.writeAddress, scratch]
  · constructor <;> simp [prepareOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
      pow, val, s.start, s.groups, Nat.cast_sub (side_pos n)]
    simpa only [Nat.cast_sub (side_pos n), Nat.cast_one] using ceil_eq n v

#print axioms exponent_run
#print axioms side_run
#print axioms prepare_run

end CVPRelease.TileCount
