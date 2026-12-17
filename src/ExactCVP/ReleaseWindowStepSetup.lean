import ExactCVP.ReleaseWindowStepLayout

/-! # Physical preparation of the two views and the scaled variance -/

namespace CVPRelease.WindowStep

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Random (bits_mul_le)
open CVPBase
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized diagonals predecessors denominator)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction Represents Arrays pivots power fourth scaled)
open ExpLoop (Exact)

variable {m n h a i H : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window}

/-- Walk the cache layout from the square to the final scale word. -/
def pointerOps : Ops :=
  [.mul r[200] r[205] r[205], .add r[200] r[210] r[200],
   .add r[200] r[200] r[205], .add r[202] r[200] r[205], .add r[214] r[202] r[205]]

def suffixOps : Ops :=
  [.add r[200] r[200] r[211], .add r[202] r[202] r[211],
   .const r[201] 1, .const r[203] 1, .sub r[204] r[205] r[211]]

/-- The load is immediately consumed. Keep the unscaled positive numerator
in 216 for the successor and D in 215. -/
def scaleOps : Ops :=
  [.mul r[216] r[212] r[213], .mul r[209] r[213] r[213],
   .load r[215] r[214], .mul r[208] r[216] r[215], .mul r[208] r[208] r[215]]

def setup : Text := .seq (block pointerOps) (.seq (block suffixOps) (block scaleOps))

structure Pointers (a n : ℕ) (u : Memory) : Prop where
  diag : u 200 = (diagonals a n : ℤ)
  prev : u 202 = (predecessors a n : ℤ)
  den : u 214 = (denominator a n : ℤ)

structure Header (a n h : ℕ) (u : Memory) : Prop where
  nb : u 200 = ((descriptor a n h).nb : ℤ)
  db : u 202 = ((descriptor a n h).db : ℤ)
  ns : u 201 = 1
  ds : u 203 = 1
  len : u 204 = ((n-h : ℕ) : ℤ)
  ptr : u 214 = (denominator a n : ℤ)

structure Ready (a h : ℕ) (C : Cache n) (p : Fraction) (u : Memory) : Prop where
  src : PickLoop.Source (pivots C h) (descriptor a n h) (argument p C.denominator) n u
  scale : u 215 = C.denominator
  num : u 216 = (positivePair p).num

theorem pointer_exact (l : Room W a h C p H) (x : Input a h C p u) :
    Exact W (block pointerOps) u 5 setupWrites (Pointers a n) := by
  apply Exact.of_block pointerOps
  · have top := l.layout.room
    have lim := l.cacheTop
    unfold denominator predecessors diagonals CacheRAM.targets at lim
    have b := CenterRAM.addrWord (W := W) (show a ≤ W.hi by omega)
    have r := CenterRAM.addrWord (W := W) (show n ≤ W.hi by omega)
    have sq := address_word (w := W) (show n*n ≤ W.hi by omega)
    have tg := address_word (w := W) (show a+n*n ≤ W.hi by omega)
    have di := address_word (w := W) (show a+n*n+n ≤ W.hi by omega)
    have pr := address_word (w := W) (show a+n*n+n+n ≤ W.hi by omega)
    simp at sq tg di pr
    simp [pointerOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, x.rank, x.base]
    omega
  · simp [pointerOps, writesIn, Named.Op.lower, writeAddress, setupWrites]
  · constructor <;> simp [pointerOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      x.rank, x.base, denominator, predecessors, diagonals, CacheRAM.targets]

theorem suffix_exact (l : Room W a h C p H) (hh : h ≤ n)
    (x : Input a h C p u) (ptr : Pointers a n u) :
    Exact W (block suffixOps) u 5 setupWrites (Header a n h) := by
  apply Exact.of_block suffixOps
  · have top := l.layout.room
    have lim := l.cacheTop
    unfold denominator at lim
    have pr := CenterRAM.addrWord (W := W) (show predecessors a n ≤ W.hi by omega)
    have di := CenterRAM.addrWord (W := W) (show diagonals a n ≤ W.hi by
      unfold predecessors at lim
      omega)
    have r := CenterRAM.addrWord (W := W) (show n ≤ W.hi by omega)
    have off := CenterRAM.addrWord (W := W) (show h ≤ W.hi by omega)
    have wd := l.word
    simp [suffixOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, x.rank, x.offset, ptr.diag, ptr.prev]
    omega
  · simp [suffixOps, writesIn, Named.Op.lower, writeAddress, setupWrites]
  · constructor <;> simp [suffixOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      x.rank, x.offset, ptr.diag, ptr.prev, ptr.den, descriptor, Nat.cast_sub hh]

theorem scale_exact (l : Room W a h C p H) (high : 257 ≤ a)
    (x : Input a h C p u) (hdr : Header a n h u) :
    Exact W (block scaleOps) u 5 setupWrites (Ready a h C p) := by
  have large : 256 < denominator a n := by
    unfold denominator predecessors diagonals CacheRAM.targets
    omega
  have ne₁ : denominator a n ≠ 216 := by omega
  have ne₂ : denominator a n ≠ 209 := by omega
  have wr : writesIn {216,209,215,208} scaleOps u := by
    simp [scaleOps, writesIn, Named.Op.lower, writeAddress]
  have f := evalBlock_frame wr
  have wrAll : writesIn setupWrites scaleOps u := by
    simp [scaleOps, writesIn, Named.Op.lower, writeAddress, setupWrites]
  have fin := x.frame high ((evalBlock_frame wrAll).mono (setup_sub.trans search_sub))
  refine Exact.of_block scaleOps ?_ wrAll ?_
  · have top := l.layout.room
    have lim := l.cacheTop
    have ptr := CenterRAM.addrWord lim.le
    obtain ⟨pn, pd, sc⟩ := l.raw
    have wd := l.word
    have mul := bits_mul_le p.num p.den
    have mul' := bits_mul_le (p.num*p.den) C.denominator
    simp [scaleOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, x.num, x.den, hdr.ptr, ne₁, ne₂, x.resident.den]
    omega
  · refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fin.rank, ?_, ?_⟩, ?_, ?_⟩
    · exact (f _ (by decide)).trans hdr.nb
    · exact (f _ (by decide)).trans hdr.ns
    · exact (f _ (by decide)).trans hdr.db
    · exact (f _ (by decide)).trans hdr.ds
    · exact (f _ (by decide)).trans hdr.len
    · intro j
      rw [(addresses a n h j).1]
      exact fin.resident.diag _
    · intro j
      rw [(addresses a n h j).2]
      exact fin.resident.prev _
    all_goals simp [scaleOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
      x.num, x.den, hdr.ptr, ne₁, ne₂, x.resident.den, argument, positivePair, scaled]

theorem setup_exact (l : Room W a h C p H) (high : 257 ≤ a) (hh : h ≤ n)
    (x : Input a h C p u) : Exact W setup u 15 setupWrites (Ready a h C p) := by
  apply (pointer_exact l x).seq (j := 10) (Finset.Subset.refl _) (Finset.Subset.refl _)
  intro v f ptr
  have y := x.frame high (f.mono (setup_sub.trans search_sub))
  apply (suffix_exact l hh y ptr).seq (j := 5) (Finset.Subset.refl _) (Finset.Subset.refl _)
  intro z g hdr
  exact scale_exact l high (y.frame high (g.mono (setup_sub.trans search_sub))) hdr

#print axioms setup
#print axioms setup_exact

end CVPRelease.WindowStep
