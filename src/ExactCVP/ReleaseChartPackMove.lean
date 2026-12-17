import ExactCVP.ReleaseChartPackCopy

/-! # The complete copy and publication run -/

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

open CacheRAM (targets)

structure Moved (a : Plan d r c) (C : Cache (15*d+r)) (u : Memory) extends Copied a C u where
  published : u 155 = (a.F : ℤ)
  base : u 212 = (CacheRAM.targets a.g (15*d+r) : ℤ)
  dest : u 211 = (a.target : ℤ)
  zero : u 216 = 0

theorem Plan.cacheWide (a : Plan d r c) (C : Cache (15*d+r)) :
    cacheBits C ≤ ((a.window C).env 0).width :=
  le_trans (by unfold Plan.H; omega) (a.wide C)

/-- Copy exactly the first c full rows, then jump to the cache target
vector, skipping all unrequested rows. -/
theorem copy_exact (h : Input a C s) :
    ∃ u, ExactRun (a.window C) copyText s u (copyTicks (15*d+r) c) (copyArea a) ∧
      Moved a C u := by
  have high := a.high
  have front := a.front
  have top := a.space C
  have bound := a.cacheTop
  have cut := a.hk
  have mc := Nat.mul_le_mul_right (15*d+r) cut
  obtain ⟨v,p,len,dst,g,z,pub⟩ := first_run a C h.cursor h.rank h.cut h.base
  have vc := keepCache (a:=a) h.cache p.frame (by
    intro i hi _
    simp only [copyRegs, Finset.mem_insert, Finset.mem_singleton]
    omega)
  have size := small C
  have fit (i : ℕ) (hi : i < c*(15*d+r)) :
      bits (v (a.g+i)) ≤ ((a.window C).env 0).width := by
    let j : Fin ((15*d+r)*(15*d+r)) := ⟨i,hi.trans_le mc⟩
    have read := vc.entries j.divNat j.modNat
    rw [Nat.add_assoc, Edge.flat_index] at read
    change bits (v (a.g+j.val)) ≤ _
    rw [read]
    exact (size.entry _ _).trans (a.cacheWide C)
  obtain ⟨w,q,rows⟩ := move high (by omega : a.g+c*(15*d+r) ≤ a.F)
    (by omega) len dst g z fit
  have sub : copyRegs ⊆ copyArea a := Finset.subset_union_left.trans Finset.subset_union_left
  have sub' : GramRAM.copyLocal ∪ rg a.F (c*(15*d+r)) ⊆ copyArea a :=
    Finset.union_subset_union Finset.subset_union_right (rg_mono (Nat.le_add_right ..))
  have start := (p.enlarge sub).seq (q.enlarge sub')
  have rwq (i : ℕ) (lo : 100 ≤ i) (hi : i < 214 ∨ i = 216) : w i = v i :=
    q.frame _ (by rw [Finset.mem_union,GramRAM.mem_copyLocal,mem_rg]; omega)
  obtain ⟨x,b,num,dest,src,zero⟩ := second_run a C
    ((start.frame _ (by rw [mem_copy]; omega)).trans h.rank)
    ((start.frame _ (by rw [mem_copy]; omega)).trans h.cut)
    ((rwq _ (by decide) (by decide)).trans len) ((rwq _ (by decide) (by decide)).trans dst)
    ((rwq _ (by decide) (by decide)).trans g) ((rwq _ (by decide) (by decide)).trans z)
  have sb : ({210,211,212} : Finset ℕ) ⊆ copyRegs := by decide
  have xb := b.enlarge (sb.trans sub)
  have xc := keepCache (a:=a) h.cache (start.frame.trans xb.frame)
    (fun i hi lt => by rw [mem_copy]; omega)
  have tg (i : ℕ) (hi : i < c) :
      bits (x (targets a.g (15*d+r)+i)) ≤ ((a.window C).env 0).width := by
    have read := xc.target ((⟨i,hi⟩ : Fin c).castLE a.hk)
    rw [show x (targets a.g (15*d+r)+i) = _ from read]
    exact (size.target _).trans (a.cacheWide C)
  have bt : 257 < targets a.g (15*d+r) := by unfold targets; omega
  obtain ⟨u,last,words⟩ := move bt
    (by unfold targets Plan.target; omega : targets a.g (15*d+r)+c ≤ a.target)
    (by unfold Plan.target; omega) num dest src zero tg
  have sl : GramRAM.copyLocal ∪ rg a.target c ⊆ copyArea a :=
    Finset.union_subset_union Finset.subset_union_right
      (rg_subset (by unfold Plan.target; omega) (by unfold Plan.target; omega))
  have rl (i : ℕ) (lo : 100 ≤ i) (hi : i < 214 ∨ i = 216) : u i = x i := by
    apply last.frame
    rw [Finset.mem_union,GramRAM.mem_copyLocal,mem_rg]
    unfold Plan.target
    omega
  refine ⟨u,start.seq (xb.seq (last.enlarge sl)),⟨?_,?_⟩,
    (rl _ (by decide) (by decide)).trans ((b.frame _ (by decide)).trans
      ((rwq _ (by decide) (by decide)).trans pub)),
    (rl _ (by decide) (by decide)).trans src,(rl _ (by decide) (by decide)).trans dest,
    (rl _ (by decide) (by decide)).trans zero⟩
  · apply Edge.tableAt_iff_words.mp
    intro i j
    have lt := Edge.flat_bound i j
    rw [Nat.add_assoc, last.frame _ (by
      rw [Finset.mem_union,GramRAM.mem_copyLocal,mem_rg]; unfold Plan.target; omega),
      b.frame _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      rows _ lt, ← Nat.add_assoc]
    exact vc.entries (i.castLE a.hk) j
  · apply Edge.rowAt_iff_words.mp
    exact fun i => (words _ i.isLt).trans (xc.target (i.castLE a.hk))

theorem copy_runs (h : Input a C s) :
    Runs (a.window C) copyText s (copyTicks (15*d+r) c) (copyArea a) (Moved a C) := by
  obtain ⟨_,path,res⟩ := copy_exact h
  exact path.runs res

#print axioms copyText
#print axioms copy_exact

end CVPRelease.ChartPack
