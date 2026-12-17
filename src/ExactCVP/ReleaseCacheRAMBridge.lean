import ExactCVP.ReleaseCacheRAMReadout

/-! # Saving and restoring the four Gram descriptors in physical registers -/

namespace CVPRelease.CacheRAM

open LinftySVP.Algorithm (bits addressBits Memory State Program)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column Table dot basis)
open GramRAM (Packed Small DotInput DotLayout GramLayout dotText dotTicks dotWrites
  dotWidth dot_bits dot_fits dot_exact mem_dotWrites Placed code)
open Edge (ExactRun RowAt Fits)

variable {W : Window} {s u : Memory} {p q a m n w k : ℕ} {D : ℤ}
  {X : Data m n} {y : Column m} {S : Table m n}

/-- Entry for the fused program. Only the original table is resident. -/
structure Initial (p q a : ℕ) (D : ℤ) (X : Data m n) (y : Column m) (s : Memory) : Prop
    extends GramRAM.FullInput p q X y s where
  dest : s 230 = (a : ℤ)
  den : s 231 = D

def preserveOps : Ops :=
  [.const r[224] 1, .mul r[225] r[210] r[224], .mul r[226] r[211] r[224],
   .mul r[227] r[212] r[224], .mul r[228] r[216] r[224]]

def restoreOps : Ops :=
  [.mul r[210] r[225] r[224], .mul r[211] r[226] r[224],
   .mul r[212] r[227] r[224], .mul r[216] r[228] r[224]]

def savedRegs := rg 224 5
def restoredRegs : Finset ℕ := {210,211,212,216}

structure Saved (p q a m n : ℕ) (D : ℤ) (s : Memory) : Prop where
  one : s 224 = 1
  dim : s 225 = (m : ℤ)
  pivot : s 226 = (p : ℤ)
  original : s 227 = (q : ℤ)
  count : s 228 = (n : ℤ)
  dest : s 230 = (a : ℤ)
  den : s 231 = D

theorem preserve_exact (lay : Layout W p q a m n) (h : Initial p q a D X y s) :
    ∃ u, ExactRun W (block preserveOps) s u 5 savedRegs ∧
      GramRAM.FullInput p q X y u ∧ Saved p q a m n D u := by
  have room := lay.room
  have pe := lay.pEnd
  have qe := lay.qEnd
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wq : addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have wm : addressBits m ≤ (W.env 0).width := address_word lay.dim
  have wn : addressBits n ≤ (W.env 0).width := address_word lay.count
  have w1 : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W preserveOps s := by
    simp [preserveOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,h.dim,h.pivot,h.original,h.count,wm,wp,wq,wn,w1]
    omega
  have wr : writesIn savedRegs preserveOps s := by
    simp [preserveOps,writesIn,Named.Op.lower,writeAddress,savedRegs]
  have path := ExactRun.ofBlock preserveOps safe wr
  have lo := lay.qLow
  refine ⟨_,path,⟨(path.frame 210 (by decide)).trans h.dim,(path.frame 211 (by decide)).trans h.pivot,
    (path.frame 212 (by decide)).trans h.original,(path.frame 216 (by decide)).trans h.count,
    fun j hj l => (path.frame _ (by rw [savedRegs,mem_rg]; omega)).trans (h.xs j hj l)⟩,
    ?_,?_,?_,?_,?_,(path.frame 230 (by decide)).trans h.dest,(path.frame 231 (by decide)).trans h.den⟩ <;>
    simp [preserveOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,h.dim,h.pivot,h.original,h.count]

theorem Saved.afterGram (h : Saved p q a m n D s) (hp : 257 < p)
    (fr : SameOutside (GramRAM.fullWrites p m n) s u) : Saved p q a m n D u := by
  have keep : ∀ x : ℕ, 224 ≤ x → x ≤ 231 → u x = s x := by
    intro x lo hi
    apply fr
    rw [GramRAM.fullWrites,GramRAM.stageWrites,Finset.mem_union,GramRAM.mem_stageLocal,mem_rg]
    omega
  exact ⟨(keep 224 (by decide) (by decide)).trans h.one,(keep 225 (by decide) (by decide)).trans h.dim,
    (keep 226 (by decide) (by decide)).trans h.pivot,(keep 227 (by decide) (by decide)).trans h.original,
    (keep 228 (by decide) (by decide)).trans h.count,(keep 230 (by decide) (by decide)).trans h.dest,
    (keep 231 (by decide) (by decide)).trans h.den⟩

theorem restore_exact (lay : Layout W p q a m n) (h : Saved p q a m n D s)
    (xs : Packed s q X y) (ys : Packed s p S.cols S.target) :
    ∃ u, ExactRun W (block restoreOps) s u 4 restoredRegs ∧ Input p q a D X y S u := by
  have room := lay.room
  have pe := lay.pEnd
  have qe := lay.qEnd
  have wp : addressBits p ≤ (W.env 0).width := address_word (i := p) (by omega)
  have wq : addressBits q ≤ (W.env 0).width := address_word (i := q) (by omega)
  have wm : addressBits m ≤ (W.env 0).width := address_word lay.dim
  have wn : addressBits n ≤ (W.env 0).width := address_word lay.count
  have w1 : 1 ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W restoreOps s := by
    simp [restoreOps,safeBlock,safeOp,Named.Op.lower,instruction,eval,operands,memoryAddresses,
      Finsupp.update_apply,h.one,h.dim,h.pivot,h.original,h.count,wm,wp,wq,wn,w1]
    omega
  have wr : writesIn restoredRegs restoreOps s := by
    simp [restoreOps,writesIn,Named.Op.lower,writeAddress,restoredRegs]
  have path := ExactRun.ofBlock restoreOps safe wr
  have high : ∀ x : ℕ, 217 ≤ x → evalBlock restoreOps s x = s x := by
    intro x _
    apply path.frame
    simp only [restoredRegs, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hp := lay.pLow
  have hq := lay.qLow
  refine ⟨_,path,?_,?_,?_,?_,(high 230 (by decide)).trans h.dest,(high 231 (by decide)).trans h.den,
    fun j hj l => (high _ (by omega)).trans (xs j hj l),
    fun j hj l => (high _ (by omega)).trans (ys j hj l)⟩ <;>
    simp [restoreOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,h.one,h.dim,h.pivot,
      h.original,h.count]

/-- Cut-wise version of the existing 85-instruction routine. -/
theorem gram_exact (lay : GramLayout W p q m n) (input : GramRAM.FullInput p q X y s)
    (small : Small w X y) (spare : w ≤ (W.env 0).width) (stages : GramRAM.AtCuts W X y) :
    ∃ u, ExactRun W GramRAM.fullText s u (GramRAM.fullTicks m n) (GramRAM.fullWrites p m n) ∧
      GramRAM.Snapshot p q X y (GramCore.run X y n) n u := by
  obtain ⟨v,init,ready⟩ := GramRAM.copy_exact lay input small spare
  obtain ⟨u,loop,done,_⟩ := GramRAM.gram_suffix lay stages n 0 (Nat.zero_add n) ready.start
  exact ⟨u,(init.enlarge (GramRAM.copy_sub_full p m n)).seq
    (loop.enlarge (GramRAM.gram_sub_full p m n)),done⟩

#print axioms preserveOps
#print axioms restoreOps
#print axioms preserve_exact
#print axioms restore_exact
#print axioms gram_exact
end CVPRelease.CacheRAM
