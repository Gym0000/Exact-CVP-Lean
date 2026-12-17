import ExactCVP.ReleaseHashBlockIndices
import ExactCVP.ReleaseHashBlockCell

/-! # Stable resident data and the write footprint of each pass -/

namespace CVPRelease.HashBlock

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Edge (ExactRun)

variable {N P B D r l target base dst : ℕ} {rhs : ℤ} {x : Block N}
  {W : Window} {m u : Memory}

/-- The two parts of the entry ABI remain available throughout the run. -/
structure Inputs (x : Block N) (P base dst D r l target : ℕ) (rhs : ℤ) (m : Memory) : Prop where
  encoded : BlockABI.Encoded m base x
  request : BlockABI.Request m N P base dst D r l target rhs

theorem Inputs.keep (h : Inputs x P base dst D r l target rhs m) (lay : Layout W N P base dst)
    (fr : SameOutside (writes dst P) m u) : Inputs x P base dst D r l target rhs u := by
  have cell (q : ℕ) (lo : base ≤ q) (hi : q ≤ base+N*N+N*N) (i j : Fin N) :
      u (q+i.val*N+j.val) = m (q+i.val*N+j.val) := by
    have := Edge.flat_bound i j
    exact fr _ (lay.protect (by omega) (by omega))
  have reg (a : ℕ) (lo : 210 ≤ a) (hi : a ≤ 255) := fr a (lay.descriptor lo hi)
  obtain ⟨⟨ha,hb,hc⟩, req⟩ := h
  exact ⟨⟨fun i j => (cell base le_rfl (by omega) i j).trans (ha i j),
    fun i j => (cell (base+N*N) (by omega) (by omega) i j).trans (hb i j),
    fun i j => (cell (base+N*N+N*N) (by omega) le_rfl i j).trans (hc i j)⟩,
    (reg 210 (by decide) (by decide)).trans req.dim,
    (reg 211 (by decide) (by decide)).trans req.side,
    (reg 212 (by decide) (by decide)).trans req.source,
    (reg 213 (by decide) (by decide)).trans req.fields,
    (reg 214 (by decide) (by decide)).trans req.denom,
    (reg 215 (by decide) (by decide)).trans req.multiplier,
    (reg 242 (by decide) (by decide)).trans req.shift,
    (reg 243 (by decide) (by decide)).trans req.goal,
    (reg 244 (by decide) (by decide)).trans req.test⟩

/-- The guard preserves the header, descriptors, constants and plane pointers. -/
structure Ready (x : Block N) (P base dst D r l target : ℕ) (rhs : ℤ) (m : Memory) : Prop where
  inputs : Inputs x P base dst D r l target rhs m
  one : m 20 = 1
  zero : m 21 = 0
  cut : m 22 = (P : ℤ) + N - 1
  second : m 24 = ((base+N*N : ℕ) : ℤ)
  third : m 25 = ((base+N*N+N*N : ℕ) : ℤ)
  outA : m 26 = ((dst+1 : ℕ) : ℤ)
  outB : m 27 = ((dst+1+P*P : ℕ) : ℤ)
  outC : m 28 = ((dst+1+P*P+P*P : ℕ) : ℤ)
  modulus : m 29 = blocks P * (D : ℤ)
  stream : m 202 = (dst : ℤ)
  length : m 203 = (OutStream.zwtCount P : ℤ)
  header : m dst = (P : ℤ)

theorem Ready.regs (h : Ready x P base dst D r l target rhs m) : HashRegs P D r l m :=
  ⟨h.modulus, h.inputs.request.denom, h.inputs.request.multiplier, h.inputs.request.shift⟩

def loopWrites (dst P : ℕ) : Finset ℕ :=
  rg 30 7 ∪ {40,41,256} ∪ rg (dst+1) (3*(P*P))

theorem mem_loopWrites {a : ℕ} : a ∈ loopWrites dst P ↔
    ((30 ≤ a ∧ a < 37) ∨ a = 40 ∨ a = 41 ∨ a = 256) ∨
      dst+1 ≤ a ∧ a < dst+1+3*(P*P) := by
  simp only [loopWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]

theorem loop_subset (dst P : ℕ) : loopWrites dst P ⊆ writes dst P := by
  intro a ha
  rw [mem_loopWrites] at ha
  rw [mem_writes, mem_scratch]
  omega

theorem loop_control (dst P : ℕ) : ctl ∈ loopWrites dst P :=
  mem_loopWrites.mpr (.inl (.inr (.inr (.inr rfl))))

theorem Ready.keep (h : Ready x P base dst D r l target rhs m) (lay : Layout W N P base dst)
    (fr : SameOutside (loopWrites dst P) m u) : Ready x P base dst D r l target rhs u := by
  have lo := lay.dstLow
  have low (i : ℕ) (hi : i < 30 ∨ i = 202 ∨ i = 203 ∨ i = dst) : u i = m i :=
    fr i (by rw [mem_loopWrites]; omega)
  exact ⟨h.inputs.keep lay (fr.mono (loop_subset ..)), (low 20 (by omega)).trans h.one,
    (low 21 (by omega)).trans h.zero, (low 22 (by omega)).trans h.cut,
    (low 24 (by omega)).trans h.second, (low 25 (by omega)).trans h.third,
    (low 26 (by omega)).trans h.outA, (low 27 (by omega)).trans h.outB,
    (low 28 (by omega)).trans h.outC, (low 29 (by omega)).trans h.modulus,
    (low 202 (by omega)).trans h.stream, (low 203 (by omega)).trans h.length,
    (low dst (by omega)).trans h.header⟩

/-- The three isolated dynamic destinations in one iteration. -/
def passWrites (dst P k : ℕ) : Finset ℕ :=
  rg 30 7 ∪ {40,41,dst+1+k,dst+1+P*P+k,dst+1+P*P+P*P+k}

theorem mem_passWrites {a k : ℕ} : a ∈ passWrites dst P k ↔
    (30 ≤ a ∧ a < 37) ∨ a = 40 ∨ a = 41 ∨ a = dst+1+k ∨
      a = dst+1+P*P+k ∨ a = dst+1+P*P+P*P+k := by
  simp only [passWrites, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]

theorem pass_subset (dst : ℕ) (k : Fin (P*P)) : passWrites dst P k.val ⊆ loopWrites dst P := by
  intro a ha
  rw [mem_passWrites] at ha
  rw [mem_loopWrites]
  omega

theorem Offsets.keep {i j : Fin N} {k addr : ℕ} (h : Offsets k i j m)
    (hi : 256 < addr) (fr : SameOutside {40,41,addr} m u) : Offsets k i j u := by
  have low (a : ℕ) (ha : a < 40) : u a = m a := by
    apply fr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact ⟨(low 30 (by decide)).trans h.index, (low 35 (by decide)).trans h.forward,
    (low 36 (by decide)).trans h.reverse⟩

/-- All low addresses outside the declared footprint and all high words
outside the destination are preserved. This includes register 204. -/
theorem preserved (fr : SameOutside (writes dst P) m u) (low : 256 < dst) :
    u 204 = m 204 ∧ (∀ i : ℕ, 210 ≤ i → i ≤ 255 → u i = m i) ∧
    ∀ i : ℕ, 256 < i → i ∉ rg dst (OutStream.zwtCount P) → u i = m i := by
  refine ⟨fr 204 (by rw [mem_writes, mem_scratch]; omega), ?_, ?_⟩
  · exact fun i lo hi => fr i (by rw [mem_writes, mem_scratch]; omega)
  · intro i hi away
    apply fr
    rw [writes, Finset.mem_union, mem_scratch, not_or]
    exact ⟨by omega, away⟩

end CVPRelease.HashBlock

#print axioms CVPRelease.HashBlock.Inputs.keep
#print axioms CVPRelease.HashBlock.Ready.keep
#print axioms CVPRelease.HashBlock.preserved
