import ExactCVP.ReleasePickScanScale

/-!
# Reading the original diagonal and before array

The adapter reads D from 210 and the unscaled variance numerator from
211. Its denominator is still in 209. Only 208 is newly writable.
The remaining registers and instructions are exactly those of `pair`.
-/

namespace CVPRelease.PickScan

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)


def scaleOps : Ops := [.mul r[208] r[211] r[210], .mul r[208] r[208] r[210]]
def cachePair : Text := .seq (block scaleOps) pair
def cacheWrites := insert 208 pairWrites

theorem cache_clean : coinFree (lowered cachePair) = true := rfl
theorem cache_size : (lowered cachePair).size = 70 := rfl
theorem cache_checked : VarianceRAM.checked (CenterRAM.image cachePair) = true := rfl
theorem cache_card : cacheWrites.card = 19 := by decide
theorem pair_sub : pairWrites ⊆ cacheWrites := Finset.subset_insert _ _

structure CacheInput {m : ℕ} (a : Fin m → Fraction) (d : Arrays) (p : Fraction)
    (n i : ℕ) (D : ℤ) (u : Memory) : Prop extends Resident a d u where
  rank : u 205 = (n : ℤ)
  dyadic : u 206 = (Pick.N n : ℤ)
  pow : u 207 = (power n i : ℤ)
  vn : u 211 = p.num
  vd : u 209 = p.den
  scale : u 210 = D

variable {m n i H : ℕ} {a : Fin m → Fraction} {d : Arrays} {p : Fraction}
  {W : Window} {u v : Memory} {xs : Fin m → ℚ} {s : ℚ}
variable {D : ℤ}

theorem CacheInput.frame (h : CacheInput a d p n i D u) (sep : Apart d m cacheWrites)
    (f : SameOutside cacheWrites u v) : CacheInput a d p n i D v :=
  ⟨⟨(f 200 (by decide)).trans h.nb, (f 201 (by decide)).trans h.ns,
    (f 202 (by decide)).trans h.db, (f 203 (by decide)).trans h.ds,
    (f 204 (by decide)).trans h.len, fun j => (f _ (sep.num j)).trans (h.num j),
    fun j => (f _ (sep.den j)).trans (h.den j)⟩,
    (f 205 (by decide)).trans h.rank, (f 206 (by decide)).trans h.dyadic,
    (f 207 (by decide)).trans h.pow, (f 211 (by decide)).trans h.vn,
    (f 209 (by decide)).trans h.vd, (f 210 (by decide)).trans h.scale⟩

def cacheBits (a : Fin m → Fraction) (p : Fraction) (n i : ℕ) (D : ℤ) :=
  pairBits a p n i + 2 * ScalarBounds.bits D.natAbs

theorem cache_fit (fit : cacheBits a p n i D ≤ H) :
    pairBits a (scaled p D) n i ≤ H ∧ bits p.num ≤ H ∧ bits D ≤ H ∧
    bits (p.num * D) ≤ H := by
  unfold cacheBits at fit
  rw [ScalarBounds.bits_eq_size] at fit
  change pairBits a p n i + 2*bits D ≤ H at fit
  obtain ⟨⟨field, rank⟩, hN, hp⟩ := pair_le.mp (le_refl (pairBits a p n i))
  obtain ⟨⟨hn, hd⟩, all⟩ := fields_le.mp field
  have := LinftySVP.Random.bits_mul_le p.num D
  have := LinftySVP.Random.bits_mul_le (p.num * D) D
  rw [pair_le, fields_le]
  dsimp only [scaled]
  refine ⟨⟨⟨⟨by omega, fun j => ?_⟩, by omega⟩, by omega⟩, by omega⟩
  have := all j
  omega

theorem scale_run (l : Layout W d m (pairWidth H)) (fit : cacheBits a p n i D ≤ H)
    (sep : Apart d m cacheWrites) (h : CacheInput a d p n i D u) :
    Runs W (block scaleOps) u 2 cacheWrites (PairInput a d (scaled p D) n i) := by
  have wr : writesIn cacheWrites scaleOps u := by
    simp [scaleOps, writesIn, Named.Op.lower, writeAddress, cacheWrites]
  have keep := h.frame sep (evalBlock_frame wr)
  refine Runs.block scaleOps ?_ wr ⟨keep.toResident, keep.rank, keep.dyadic, keep.pow, ?_, keep.vd⟩
  · have room := l.room
    have wide := l.word
    rw [pairWidth_eq] at wide
    obtain ⟨_, hn, hd, prod⟩ := cache_fit fit
    simp [scaleOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, h.vn, h.scale]
    omega
  · simp [scaleOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, h.vn, h.scale, scaled]

theorem cache_run (l : Layout W d m (pairWidth H)) (fit : cacheBits a p n i D ≤ H)
    (sep : Apart d m cacheWrites) (hx : ∀ j, Represents (a j) (xs j * (D : ℚ)^2))
    (hs : Represents p s) (pos : 0 < D) (h : CacheInput a d p n i D u) :
    Runs W cachePair u (2+visitsCost xs s n i) cacheWrites
      (fun v => Output xs s n i v ∧ CacheInput a d p n i D v) := by
  apply (scale_run l fit sep h).seq_same
  intro v fr hv
  apply (scale_pair l (cache_fit fit).1 (sep.sub pair_sub) hx hs pos hv).mono pair_sub le_rfl
  exact fun _ f out => ⟨out.1, h.frame sep (fr.trans (f.mono pair_sub))⟩

#print axioms cachePair
#print axioms cacheBits
#print axioms cache_fit
#print axioms cache_run

end CVPRelease.PickScan
