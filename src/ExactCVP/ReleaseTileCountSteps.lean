import ExactCVP.ReleaseTileCountSetup

/-! # The twelve physical instructions of one group -/

namespace CVPRelease.TileCount

open CVP.BlockSearch BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

variable {w : Window} {b n v base j acc x y : ℕ} {m : Memory} {xs : Rows}

/-- Both loads are from the unread part of the original stream. The
second address is checked after the first two register updates. -/
theorem fetch_run (r : Room w n (countBits b)) (s : Source w b base ((x,y) :: xs))
    (data : WordsAt m base (encodeRows ((x,y) :: xs))) (live : Live n v base j acc m) :
    Runs w (block fetchOps) m 4 scratch (fun u =>
      Live n v (base+2) j acc u ∧ u 27 = (x : ℤ) ∧ u 28 = (y : ℤ)) := by
  change WordsAt m base ((x : ℤ) :: (y : ℤ) :: encodeRows xs) at data
  obtain ⟨first, second, _⟩ := (wordsAt_cons.trans (and_congr_right fun _ => wordsAt_cons)).mp data
  have hi := r.bank
  have bound := s.stop
  rw [List.length_cons] at bound
  have free : base+1 ∉ scratch := by
    intro bad
    apply Finset.disjoint_left.mp s.free (scratch_sub bad)
    rw [mem_rg, List.length_cons]
    omega
  rw [mem_scratch] at free
  have ne₁ : base+1 ≠ 27 := by omega
  have ne₂ : base+1 ≠ 24 := by omega
  obtain ⟨hx, hy⟩ := s.rows (x,y) List.mem_cons_self
  have wx : addressBits x ≤ (w.env 0).width := r.data (extend_field hx)
  have wy : addressBits y ≤ (w.env 0).width := r.data (extend_field hy)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := r.small (x := 1) (by decide)
  have wp : addressBits base ≤ (w.env 0).width := address_word (i := base) (by omega)
  have wp' : bits ((base : ℤ) + 1) ≤ (w.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word (by omega)
  have addr : ((base : ℤ) + 1).toNat = base+1 := by omega
  apply Runs.block
  · simp [fetchOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, live.one, live.ptr, first, second,
      ne₁, ne₂, addr, one, wx, wy, wp, wp']
    omega
  · simp [fetchOps, writesIn, Named.Op.lower, Op.writeAddress, scratch]
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      simp [fetchOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        live.one, live.size, live.bias, live.depth, live.ptr, live.todo, live.sum,
        first, second, ne₁, ne₂, addr]
    omega

/-- The same positive divisor and bias are used for both row counts. -/
theorem round_run (r : Room w n (countBits b)) (hx : x < 2^b) (hy : y < 2^b)
    (live : Live n v base j acc m) (vx : m 27 = (x : ℤ)) (vy : m 28 = (y : ℤ)) :
    Runs w (block roundOps) m 4 scratch (fun u =>
      Live n v base j acc u ∧ u 27 = (blocks x (side n) : ℤ) ∧
      u 28 = (blocks y (side n) : ℤ)) := by
  have hi := r.bank
  have wt : bits (m 21) ≤ (w.env 0).width := live.size ▸ side_word r
  have wb : bits (m 22) ≤ (w.env 0).width := live.bias ▸ bias_word r
  have wx : bits (m 27) ≤ (w.env 0).width := vx ▸ r.data (extend_field hx)
  have wy : bits (m 28) ≤ (w.env 0).width := vy ▸ r.data (extend_field hy)
  have wa : bits (m 27 + m 22) ≤ (w.env 0).width := by
    rw [vx, live.bias]
    exact numerator_word r hx
  have wc : bits (m 28 + m 22) ≤ (w.env 0).width := by
    rw [vy, live.bias]
    exact numerator_word r hy
  apply Runs.block
  · simp [roundOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, wt, wb, wx, wy, wa, wc]
    omega
  · simp [roundOps, writesIn, Named.Op.lower, Op.writeAddress, scratch]
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
      simp [roundOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply,
        live.one, live.size, live.bias, live.depth, live.ptr, live.todo, live.sum, vx, vy, ceil_eq]

/-- Even when the third dimension vanishes we bound the first product
independently. The incoming accumulator is bounded by the loop invariant. -/
theorem accumulate_run (r : Room w n (countBits b)) (hv : v < 2^b)
    (hx : x < 2^b) (hy : y < 2^b) (left : j+1 < 2^b) (small : acc < 2^countBits b)
    (live : Live n v base (j+1) acc m) (vx : m 27 = (blocks x (side n) : ℤ))
    (vy : m 28 = (blocks y (side n) : ℤ)) :
    Runs w (block accumulateOps) m 4 scratch (Live n v base j (acc + volume n v (x,y))) := by
  have hi := r.bank
  have wx : bits (m 27) ≤ (w.env 0).width := vx ▸ rounded_word r hx
  have wy : bits (m 28) ≤ (w.env 0).width := vy ▸ rounded_word r hy
  have wv : bits (m 23) ≤ (w.env 0).width := live.depth ▸ rounded_word r hv
  have wa : bits (m 27 * m 28) ≤ (w.env 0).width := by
    rw [vx, vy, ← Nat.cast_mul]
    exact (r.pow (e := b+b) (by unfold countBits; omega)).mono (area_le n hx hy)
  have wt : bits (m 27 * m 28 * m 23) ≤ (w.env 0).width := by
    rw [vx, vy, live.depth, ← Nat.cast_mul, ← Nat.cast_mul]
    exact (r.pow (e := b+b+b) (by unfold countBits; omega)).mono
      (volume_le n hv (row := (x,y)) ⟨hx, hy⟩)
  have ws : bits (m 26) ≤ (w.env 0).width := live.sum ▸ r.data small
  have wj : bits (m 25) ≤ (w.env 0).width := live.todo ▸ r.data (extend_field left)
  have one : bits (m 20) ≤ (w.env 0).width := live.one ▸ r.small (x := 1) (by decide)
  apply Runs.block
  · simp [accumulateOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, wx, wy, wv, wa, wt, ws, wj, one]
    omega
  · simp [accumulateOps, writesIn, Named.Op.lower, Op.writeAddress, scratch]
  · constructor <;> simp [accumulateOps, evalBlock, Named.Op.lower, Op.eval,
      Finsupp.update_apply, live.one, live.size, live.bias, live.depth, live.ptr,
      live.todo, live.sum, vx, vy, volume]

theorem body_run (r : Room w n (countBits b)) (hv : v < 2^b)
    (s : Source w b base ((x,y) :: xs)) (data : WordsAt m base (encodeRows ((x,y) :: xs)))
    (live : Live n v base (xs.length+1) acc m) (small : acc < 2^countBits b) :
    Runs w body m 12 scratch (Live n v (base+2) xs.length (acc + volume n v (x,y))) := by
  obtain ⟨hx, hy⟩ := s.rows (x,y) List.mem_cons_self
  apply (fetch_run r s data live).seq_same (j := 4+4)
  rintro u _ ⟨state, a, c⟩
  apply (round_run r hx hy state a c).seq_same
  rintro z _ ⟨next, roundedX, roundedY⟩
  exact accumulate_run r hv hx hy s.length small next roundedX roundedY

#print axioms fetch_run
#print axioms round_run
#print axioms accumulate_run
#print axioms body_run

end CVPRelease.TileCount
