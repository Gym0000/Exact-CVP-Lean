import ExactCVP.ReleaseDenomRAMSteps

/-! # Physical reads, Euclidean division, signed multiplication and store -/

namespace CVPRelease.DenomRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (ExactRun Observed)

variable {W : Window} {m u : Memory} {s dst l w : ℕ} {q : Fin l → Pair}

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

theorem Pointers.effective {k : ℕ} (h : Pointers m s k) :
    (m 22).toNat = s+2*k ∧ (m 23).toNat = s+2*k+1 := by
  rw [h.num, h.den, Int.toNat_natCast, Int.toNat_natCast]
  exact ⟨rfl, rfl⟩

/-- The first pass has just one indirect read. The accumulator is already
the product of all strictly higher slots. -/
theorem factor_exact (i : Fin l) (lay : Layout W s dst l) (h : Ready s dst q m)
    (live : Live m i.val (suffix q (i.val+1))) (ptr : Pointers m s i.val)
    (wide : payload q ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block factorOps) m u 2 firstWrites ∧ Live u i.val (suffix q i.val) := by
  obtain ⟨lo, hi, _⟩ := lay.addresses i
  have addr : bits (m 23) ≤ (W.env 0).width := by rw [ptr.den]; exact address_word hi.le
  have wd : addressBits (q i).den ≤ (W.env 0).width := (pair_bits q i).2.trans wide
  have wa : addressBits (suffix q (i.val+1)) ≤ (W.env 0).width := (suffix_bits q (i.val+1)).trans wide
  have safe : safeBlock W factorOps m := by
    simp [factorOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, ptr.effective.2, live.acc, h.den i, addr, wd, wa]
    omega
  have wr : writesIn firstWrites factorOps m := by
    simp [factorOps, writesIn, Named.Op.lower, writeAddress, mem_first]
  refine ⟨_, ExactRun.ofBlock factorOps safe wr, ?_⟩
  rw [suffix_step]
  constructor <;> simp [factorOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    live.one, live.count, live.acc, ptr.effective.2, h.den i]

/-- The division is on two positive integers. The signed numerator enters
only the multiplication. The returned quotient is the exact cofactor. -/
theorem scale_exact (i : Fin l) (lay : Layout W s dst l) (h : Ready s dst q m)
    (live : Live m i.val (product q)) (ptr : Pointers m s i.val)
    (wide : payload q ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block scaleOps) m u 4 {22,23} ∧ Live u i.val (product q) ∧
      u 22 = scaled q i ∧ u 23 = ((product q / (q i).den : ℕ) : ℤ) := by
  obtain ⟨lo, hi, _⟩ := lay.addresses i
  have wa : bits (m 22) ≤ (W.env 0).width := by rw [ptr.num]; exact address_word (by omega)
  have wb : bits (m 23) ≤ (W.env 0).width := by rw [ptr.den]; exact address_word hi.le
  have wn := (pair_bits q i).1.trans wide
  have wd : addressBits (q i).den ≤ (W.env 0).width := (pair_bits q i).2.trans wide
  have wp : addressBits (product q) ≤ (W.env 0).width := (product_bits q).trans wide
  have wq := (quotient_bits q i).trans wide
  have ne : s + 2*i.val ≠ 23 := by omega
  have safe : safeBlock W scaleOps m := by
    simp [scaleOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, ptr.effective.1, ptr.effective.2,
      ne, h.num i, h.den i, live.acc, wa, wb, wn, wd, wp, wq]
    omega
  have wr : writesIn {22,23} scaleOps m := by
    simp [scaleOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_, ExactRun.ofBlock scaleOps safe wr, ⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp [scaleOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, live.one,
      live.count, live.acc, ptr.effective.1, ptr.effective.2, ne, h.num i, h.den i,
      scaled, Int.natCast_ediv]

/-- The old output word need not have any particular value or width. -/
theorem store_exact (i : Fin l) (lay : Layout W s dst l) (dest : m 212 = (dst : ℤ))
    (live : Live m i.val (product q)) (word : m 22 = scaled q i)
    (wide : payload q ≤ (W.env 0).width) :
    ∃ u, ExactRun W (block storeOps) m u 2 {23, dst+i.val} ∧ Live u i.val (product q) ∧
      u (dst+i.val) = scaled q i := by
  obtain ⟨_, _, lo, hi⟩ := lay.addresses i
  have wd : addressBits dst ≤ (W.env 0).width := address_word (i := dst) (by omega)
  have wi : addressBits i.val ≤ (W.env 0).width := address_word (i := i.val) (by omega)
  have wa : bits ((dst : ℤ) + i.val) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    exact address_word hi.le
  have ws := (scaled_bits q i).trans wide
  have eff : ((dst : ℤ) + i.val).toNat = dst + i.val := by omega
  have safe : safeBlock W storeOps m := by
    simp [storeOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, dest, live.count, word, wd, wi, wa, ws, eff]
    omega
  have wr : writesIn {23, dst+i.val} storeOps m := by
    simp [storeOps, writesIn, Named.Op.lower, writeAddress, eval, Finsupp.update_apply,
      dest, live.count, eff]
  have path := ExactRun.ofBlock storeOps safe wr
  refine ⟨_, path, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (path.frame _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans
      live.one
  · exact (path.frame _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans
      live.count
  · exact (path.frame _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)).trans
      live.acc
  · simp [storeOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, dest,
      live.count, word, eff]

#print axioms factor_exact
#print axioms scale_exact
#print axioms store_exact

end CVPRelease.DenomRAM
