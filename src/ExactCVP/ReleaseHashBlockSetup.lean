import ExactCVP.ReleaseHashBlockFrame

/-! # Twenty setup instructions with no scratch preconditions -/

namespace CVPRelease.HashBlock

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Edge (ExactRun)

variable {N P B D r l target base dst : ℕ} {rhs : ℤ} {x : Block N}
  {W : Window} {m u : Memory}

/-- Starting from the actual side and denominator, compute the countdown and
the full modulus. The fourth and eighth powers are temporary values in 29. -/
theorem power_exact (room : 256 < W.hi) (side : m 211 = (P : ℤ)) (den : m 214 = (D : ℤ))
    (hp : P.size ≤ B) (hd : D.size ≤ B) (hw : width B ≤ W.width) :
    ∃ u, ExactRun W (block powerOps) m u 5 {29,30} ∧
      u 29 = blocks P * (D : ℤ) ∧ u 30 = ((P*P : ℕ) : ℤ) := by
  have w : 11*B+1 ≤ (W.env 0).width := by
    unfold width at hw
    simp only [Window.env]
    omega
  have p : addressBits P ≤ B := hp
  have d : addressBits D ≤ B := hd
  have wp : bits (P : ℤ) ≤ B := hp
  have sq := (bits_mul_bound _ _).trans (Nat.add_le_add wp wp)
  have four := (bits_mul_bound _ _).trans (Nat.add_le_add sq sq)
  have eight := (bits_mul_bound _ _).trans (Nat.add_le_add four four)
  have ten := (bits_mul_bound _ _).trans (Nat.add_le_add eight sq)
  have safe : safeBlock W powerOps m := by
    simp [powerOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, side, den]
    omega
  have wr : writesIn {29,30} powerOps m := by
    simp [powerOps, writesIn, Named.Op.lower, Op.writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [powerOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, side, den,
    power_value]

/-- Compute the source plane pointers with stride N². -/
theorem source_exact (lay : Layout W N P base dst) (fit : N ≤ P)
    (dim : m 210 = (N : ℤ)) (side : m 211 = (P : ℤ)) (src : m 212 = (base : ℤ)) :
    ∃ u, ExactRun W (block sourceOps) m u 7 (rg 20 6) ∧
      u 20 = 1 ∧ u 21 = 0 ∧ u 22 = (P : ℤ) + N - 1 ∧
      u 24 = ((base+N*N : ℕ) : ℤ) ∧ u 25 = ((base+N*N+N*N : ℕ) : ℤ) := by
  have room := lay.room
  have cap := lay.cutoff fit
  have e := lay.srcEnd
  have wp : addressBits P ≤ (W.env 0).width := address_word lay.side
  have wn : addressBits N ≤ (W.env 0).width := address_word (by omega)
  have wb : addressBits base ≤ (W.env 0).width := address_word (by omega)
  have w0 : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have ws : bits ((P : ℤ) + N) ≤ (W.env 0).width := word_between (by omega) (by omega)
  have wq : bits ((N : ℤ) * N) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact address_word lay.inputSquare
  have w1 : bits ((base : ℤ) + (N : ℤ)*N) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    exact address_word (by omega)
  have safe : safeBlock W sourceOps m := by
    simp [sourceOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, side, dim, src,
      wp, wn, wb, w0, ws, wq, w1, Writer.word_one]
    omega
  have wr : writesIn (rg 20 6) sourceOps m := by
    simp [sourceOps, writesIn, Named.Op.lower, Op.writeAddress]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [sourceOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, dim, side, src]

/-- Only the dimension is stored during setup. The three output planes may
still contain arbitrary values, including words wider than the budget. -/
theorem dest_exact (lay : Layout W N P base dst)
    (one : m 20 = 1) (zero : m 21 = 0) (side : m 211 = (P : ℤ))
    (dest : m 213 = (dst : ℤ)) (square : m 30 = ((P*P : ℕ) : ℤ)) :
    ∃ u, ExactRun W (block destOps) m u 8 {26,27,28,202,203,dst} ∧
      u 26 = ((dst+1 : ℕ) : ℤ) ∧ u 27 = ((dst+1+P*P : ℕ) : ℤ) ∧
      u 28 = ((dst+1+P*P+P*P : ℕ) : ℤ) ∧ u 202 = (dst : ℤ) ∧
      u 203 = (OutStream.zwtCount P : ℤ) ∧ u dst = (P : ℤ) := by
  have lo := lay.dstLow
  have e := lay.dstEnd
  unfold OutStream.zwtCount at e
  have wp : addressBits P ≤ (W.env 0).width := address_word lay.side
  have wq : bits (m 30) ≤ (W.env 0).width := by rw [square]; exact address_word lay.square
  have wd : addressBits dst ≤ (W.env 0).width := address_word (by omega)
  have w0 : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
  have wa : bits ((dst : ℤ)+1) ≤ (W.env 0).width := word_between (by omega) (by omega)
  have wb : bits ((dst : ℤ)+1+m 30) ≤ (W.env 0).width := word_between (by omega) (by omega)
  have w2 : bits (m 30+m 30) ≤ (W.env 0).width := word_between (by omega) (by omega)
  have w3 : bits (m 30+m 30+m 30) ≤ (W.env 0).width := word_between (by omega) (by omega)
  have safe : safeBlock W destOps m := by
    simp [destOps, safeBlock, safeOp, Named.Op.lower, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, side, dest, one, zero,
      wp, wq, wd, w0, wa, wb, w2, w3, Writer.word_one]
    omega
  have wr : writesIn {26,27,28,202,203,dst} destOps m := by
    simp [destOps, writesIn, Named.Op.lower, Op.writeAddress, Op.eval, Finsupp.update_apply, dest]
  refine ⟨_, ExactRun.ofBlock _ safe wr, ?_⟩
  simp [destOps, evalBlock, Named.Op.lower, Op.eval, Finsupp.update_apply, one, zero, dest,
    side, square, OutStream.zwtCount, show 26 ≠ dst by omega, show 27 ≠ dst by omega,
    show 28 ≠ dst by omega, show 202 ≠ dst by omega, show 203 ≠ dst by omega]
  ring

theorem setup_exact (lay : Layout W N P base dst) (fit : N ≤ P)
    (input : Inputs x P base dst D r l target rhs m) (h : Widths x P D r l target rhs B)
    (hw : width B ≤ W.width) :
    ∃ u, ExactRun W setup m u 20 (writes dst P) ∧
      Ready x P base dst D r l target rhs u ∧ u 30 = ((P*P : ℕ) : ℤ) := by
  have req := input.request
  obtain ⟨s, a, modVal, sq⟩ := power_exact lay.room req.side req.denom h.side h.denom hw
  obtain ⟨t, b, one, zero, cut, srcB, srcC⟩ := source_exact lay fit
    ((a.frame _ (by simp)).trans req.dim) ((a.frame _ (by simp)).trans req.side)
    ((a.frame _ (by simp)).trans req.source)
  have sq' := (b.frame 30 (by simp)).trans sq
  obtain ⟨u, c, outA, outB, outC, stream, len, header⟩ := dest_exact lay one zero
    ((b.frame _ (by simp)).trans ((a.frame _ (by simp)).trans req.side))
    ((b.frame _ (by simp)).trans ((a.frame _ (by simp)).trans req.fields)) sq'
  have sa : ({29,30} : Finset ℕ) ⊆ writes dst P := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_writes, mem_scratch]
    omega
  have sb : rg 20 6 ⊆ writes dst P := by
    intro i hi
    rw [mem_rg] at hi
    rw [mem_writes, mem_scratch]
    omega
  have sc : ({26,27,28,202,203,dst} : Finset ℕ) ⊆ writes dst P := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_writes, mem_scratch]
    omega
  have path := (a.enlarge sa).seq ((b.enlarge sb).seq (c.enlarge sc))
  have keep (i : ℕ) (hi : i < 26 ∨ i = 29 ∨ i = 30) : u i = t i := by
    have := lay.dstLow
    apply c.frame
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact ⟨u, path, ⟨input.keep lay path.frame, (keep 20 (by decide)).trans one,
    (keep 21 (by decide)).trans zero, (keep 22 (by decide)).trans cut,
    (keep 24 (by decide)).trans srcB, (keep 25 (by decide)).trans srcC, outA, outB, outC,
    (keep 29 (by decide)).trans ((b.frame _ (by simp)).trans modVal), stream, len, header⟩,
    (keep 30 (by decide)).trans sq'⟩

end CVPRelease.HashBlock

#print axioms CVPRelease.HashBlock.power_exact
#print axioms CVPRelease.HashBlock.setup_exact
