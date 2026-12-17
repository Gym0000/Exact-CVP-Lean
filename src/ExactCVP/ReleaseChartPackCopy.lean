import ExactCVP.ReleaseChartPackSpec

/-! # Two contiguous transfers from the common-scale cache -/

namespace CVPRelease.ChartPack

open LinftySVP.Algorithm (Memory bits addressBits Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open Edge (ExactRun)

variable {d r c : ℕ} {a : Plan d r c} {C : Cache (15*d+r)} {W : Window}
    {s u : Memory}

open CacheRAM (targets diagonals predecessors denominator)

/-- View a flat region as the sole column of the Gram copier. Its source
and destination are distinct even when the caller supplied dirty words. -/
theorem move {src dst k : ℕ} (hi : 257 < src) (sep : src+k ≤ dst) (top : dst+k ≤ W.hi)
    (len : s 210 = (k : ℤ)) (out : s 211 = (dst : ℤ)) (base : s 212 = (src : ℤ))
    (zero : s 216 = 0) (fit : ∀ i < k, bits (s (src+i)) ≤ (W.env 0).width) :
    ∃ u, ExactRun W GramRAM.copyText s u (GramRAM.copyTicks k 0)
      (GramRAM.copyLocal ∪ rg dst k) ∧ ∀ i < k, u (dst+i) = s (src+i) := by
  let X : GramCore.Data k 0 := Fin.elim0
  let y : GramCore.Column k := fun i => s (src+i.val)
  have layout : GramRAM.GramLayout W dst src k 0 := by
    refine ⟨by omega, hi, by simpa, by simp; omega, Nat.zero_le _, ?_⟩
    exact apart_disjoint (.inl (by simpa))
  have input : GramRAM.FullInput dst src X y s := by
    refine ⟨len, out, base, by simpa, ?_⟩
    intro j hj i
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    simp [GramRAM.column, y]
  have ok : GramRAM.Small (W.env 0).width X y :=
    ⟨fun i => Fin.elim0 i, fun i => fit _ i.isLt⟩
  obtain ⟨u,path,done⟩ := GramRAM.copy_exact layout input ok le_rfl
  refine ⟨u,by simpa [GramRAM.copyWrites] using path,fun i h => ?_⟩
  simpa [y] using done.ys.target ⟨i,h⟩

theorem keepCache {E : Finset ℕ} (h : CacheRAM.Materialized a.g C s)
    (f : SameOutside E s u) (miss : ∀ i, 257 < i → i < a.F → i ∉ E) :
    CacheRAM.Materialized a.g C u := by
  have lim := a.limit
  have := a.high
  unfold denominator predecessors diagonals targets at lim
  refine ⟨fun i j => (f _ (miss _ (by omega) ?_)).trans (h.entries i j),
    fun i => (f _ (miss _ ?_ ?_)).trans (h.target i),
    fun i => (f _ (miss _ ?_ ?_)).trans (h.diag i),
    fun i => (f _ (miss _ ?_ ?_)).trans (h.prev i),
    (f _ (miss _ ?_ a.limit)).trans h.den,h.positive⟩
  · have := Edge.flat_bound i j
    omega
  all_goals simp only [denominator, predecessors, diagonals, targets]; omega

theorem Plan.top (a : Plan d r c) (C : Cache (15*d+r)) :
    a.next ≤ (a.window C).hi := by simp only [Plan.window]; omega

theorem Plan.space (a : Plan d r c) (C : Cache (15*d+r)) :
    a.F + c*(15*d+r)+4*c ≤ (a.window C).hi := by
  have h := a.top C
  unfold Plan.next Plan.pairs Plan.delta Plan.target at h
  omega

theorem Plan.cacheTop (a : Plan d r c) :
    a.g + (15*d+r)*(15*d+r) + 3*(15*d+r) < a.F := by
  have := a.old
  unfold CacheRAM.cells at this
  omega

def firstOps : Ops :=
  [.const r[216] 0, .add r[212] r[210] r[216], .mul r[210] r[156] r[153],
   .add r[211] r[113] r[216], .add r[155] r[113] r[216]]
def secondOps : Ops :=
  [.add r[211] r[211] r[210], .mul r[210] r[153] r[153],
   .add r[212] r[212] r[210], .add r[210] r[156] r[216]]
def copyText : Text := .seq (.seq (block firstOps) GramRAM.copyText)
  (.seq (block secondOps) GramRAM.copyText)
def copyTicks (l c : ℕ) := (5+GramRAM.copyTicks (c*l) 0)+(4+GramRAM.copyTicks c 0)
def copyRegs : Finset ℕ := {155,210,211,212,216}
def copyArea (a : Plan d r c) :=
  copyRegs ∪ GramRAM.copyLocal ∪ rg a.F (c*(15*d+r)+c)

theorem mem_copy {i : ℕ} :
    i ∈ copyArea a ↔ i = 155 ∨ i = 210 ∨ i = 211 ∨ i = 212 ∨ i = 216 ∨
      i = 22 ∨ i = 26 ∨ i = 27 ∨ i = 214 ∨ i = 256 ∨ (a.F ≤ i ∧ i < a.delta) := by
  simp only [copyArea, copyRegs, Finset.mem_union, GramRAM.mem_copyLocal, mem_rg,
    Finset.mem_insert, Finset.mem_singleton, Plan.delta, Plan.target]
  omega

theorem first_run (a : Plan d r c) (C : Cache (15*d+r))
    (cur : s 113 = (a.F : ℤ)) (n : s 153 = ((15*d+r : ℕ) : ℤ))
    (k : s 156 = (c : ℤ)) (g : s 210 = (a.g : ℤ)) :
    ∃ u, ExactRun (a.window C) (block firstOps) s u 5 copyRegs ∧
      u 210 = ((c*(15*d+r) : ℕ) : ℤ) ∧ u 211 = (a.F : ℤ) ∧
      u 212 = (a.g : ℤ) ∧ u 216 = 0 ∧ u 155 = (a.F : ℤ) := by
  have room := (a.layout C).room
  have top := a.space C
  have bound := a.cacheTop
  have wf := address_word (w := a.window C) (show a.F ≤ (a.window C).hi by omega)
  have wg := address_word (w := a.window C) (show a.g ≤ (a.window C).hi by omega)
  have wn := address_word (w := a.window C) (show 15*d+r ≤ (a.window C).hi by omega)
  have wk := address_word (w := a.window C) ((a.layout C).cut)
  have safe : safeBlock (a.window C) firstOps s := by
    simp [firstOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, cur, n, k, g]
    simp at wf wg wn wk
    omega
  have wr : writesIn copyRegs firstOps s := by
    simp [firstOps, writesIn, Named.Op.lower, writeAddress, copyRegs]
  refine ⟨_,ExactRun.ofBlock _ safe wr,?_,?_,?_,?_,?_⟩ <;>
    simp [firstOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,cur,n,k,g]

theorem second_run (a : Plan d r c) (C : Cache (15*d+r))
    (n : s 153 = ((15*d+r : ℕ) : ℤ)) (k : s 156 = (c : ℤ))
    (len : s 210 = ((c*(15*d+r) : ℕ) : ℤ)) (dst : s 211 = (a.F : ℤ))
    (g : s 212 = (a.g : ℤ)) (z : s 216 = 0) :
    ∃ u, ExactRun (a.window C) (block secondOps) s u 4 {210,211,212} ∧
      u 210 = (c : ℤ) ∧ u 211 = (a.target : ℤ) ∧
      u 212 = (targets a.g (15*d+r) : ℤ) ∧ u 216 = 0 := by
  have room := (a.layout C).room
  have top := a.space C
  have bound := a.cacheTop
  have wd (i : ℕ) (h : i ≤ (a.window C).hi) := address_word (w := a.window C) h
  have wf := wd a.F (by omega)
  have wg := wd a.g (by omega)
  have wn := wd (15*d+r) (by omega)
  have wk := wd c (by omega)
  have wl := wd (c*(15*d+r)) (by omega)
  have ws := wd ((15*d+r)*(15*d+r)) (by omega)
  have safe : safeBlock (a.window C) secondOps s := by
    simp [secondOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, n, k, len, dst, g, z]
    simp at wf wg wn wk wl ws
    omega
  have wr : writesIn ({210,211,212} : Finset ℕ) secondOps s := by
    simp [secondOps, writesIn, Named.Op.lower, writeAddress]
  refine ⟨_,ExactRun.ofBlock _ safe wr,?_,?_,?_,?_⟩ <;>
    simp [secondOps,evalBlock,Named.Op.lower,eval,Finsupp.update_apply,n,k,len,dst,g,z,
      targets,Plan.target]

end CVPRelease.ChartPack
