import ExactCVP.ReleaseCacheRAMLink

/-! # Empty and rank-deficient boundary executions -/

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

section NoPivots
variable {X₀ : Data m 0} {S₀ : Table m 0}

/-- With no pivots there are no loads, even from the target. The only payload
store is D. No magnitude estimate for either packed table is needed. -/
theorem zero_columns (lay : Layout W p q a m 0) (input : Input p q a D X₀ y S₀ s)
    (pos : 0 < D) (den : bits D ≤ (W.env 0).width) :
    Runs W text s 15 (writes a 0) (fun u =>
      Built p q a D X₀ y S₀ u ∧ u a = D ∧ u 38 = 1 ∧ u (a+1) = s (a+1)) := by
  obtain ⟨v,start,init⟩ := init_exact lay input den
  have ctrl : ctl ∈ writes a 0 := Finset.mem_union_left _ (mem_bank.mpr (by decide))
  obtain ⟨u,loop,out,last⟩ := ExactRun.countdown (r := r[31]) (b := rowText)
    (ticks := 0) (I := Outer p q a D X₀ y S₀) lay.room ctrl lay.count
    (fun _ _ h => h.ptr.count) (fun _ _ h => h.control lay)
    (fun _ _ bad => (Nat.not_lt_zero _ bad).elim) init
  have path := start.seq loop
  have low := lay.low
  refine path.runs ⟨⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,out.den,pos⟩,out.data.xs,out.data.ys,out.scale,
    (path.frame 230 ?_).trans input.dest,(path.frame 231 ?_).trans input.den,out.data.count,last⟩,
    out.den,out.scale,path.frame _ ?_⟩ <;>
    rw [writes,Finset.mem_union,mem_bank,mem_rg,show cells 0 = 1 by rfl] <;> omega

theorem full_zero_columns (lay : Layout W p q a m 0)
    (sep : Disjoint (rg q ((0+1)*m)) (rg p ((0+1)*m)))
    (input : Initial p q a D X₀ y s) (small : Fits w y) (spare : w ≤ (W.env 0).width)
    (pos : 0 < D) (den : bits D ≤ (W.env 0).width) :
    Runs W fullText s (8*m+33) (fullWrites p a m 0) (fun u =>
      Built p q a D X₀ y (GramCore.run X₀ y 0) u ∧ u a = D ∧ u 38 = 1 ∧ RowAt u p y) := by
  obtain ⟨v,path,ready,_⟩ := prepare_exact lay sep input ⟨fun i => Fin.elim0 i,small⟩ spare
    (fun i => Fin.elim0 i)
  rw [show 8*m+33 = prepareTicks m 0 + 15 by
    simp [prepareTicks,GramRAM.fullTicks,GramRAM.copyTicks,GramRAM.gramTicks]; omega]
  apply (path.runs (post := Input p q a D X₀ y (GramCore.run X₀ y 0)) ready).seq
  intro u _ data
  apply (zero_columns lay data pos den).result
  intro z _ h
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  simpa [GramCore.run] using h.1.ys.target

end NoPivots

section NoCoordinates
variable {X₀ : Data 0 n} {y₀ : Column 0} {S₀ : Table 0 n}

theorem empty_dot (v x : Column 0) : dot v x = 0 := by simp [GramCore.dot_eq]

theorem empty_size (pos : 0 < D) (den : bits D ≤ (W.env 0).width) :
    Size W 0 D X₀ y₀ S₀ :=
  ⟨pos,den,⟨fun _ i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun _ i => Fin.elim0 i,
    Nat.zero_le _⟩

/-- All n²+n dot calls really run, each with a failed coordinate test. -/
theorem zero_rows (lay : Layout W p q a 0 n) (input : Input p q a D X₀ y₀ S₀ s)
    (pos : 0 < D) (den : bits D ≤ (W.env 0).width) :
    Runs W text s (n*n*13+n*25+15) (writes a n) (fun u =>
      Built p q a D X₀ y₀ S₀ u ∧
      (∀ i j : Fin n, u (a+i.val*n+j.val) = 0) ∧
      ∀ i : Fin n, u (targets a n+i.val) = 0 ∧ u (diagonals a n+i.val) = 0 ∧
        u (predecessors a n+i.val) = if i.val = 0 then 1 else 0) := by
  rw [show n*n*13+n*25+15 = ticks 0 n from (rate 0 n).symm]
  apply (cache_runs lay input (empty_size pos den)).result
  intro u _ h
  have e (i : Fin n) : u (diagonals a n+i.val) = 0 :=
    (h.cache.diag i).trans (empty_dot (S₀.cols i) (X₀ i))
  refine ⟨h,fun i j => (h.cache.entries i j).trans (empty_dot (S₀.cols i) (X₀ j)),
    fun i => ⟨(h.cache.target i).trans (empty_dot (S₀.cols i) y₀),e i,?_⟩⟩
  rw [(h.cache.predecessor i).2]
  split
  · rfl
  · exact e ⟨i.val-1,by omega⟩

/-- Even the combined image handles m=0, n>0, outside the rank hypothesis.
The total integer operations in Gram still have well-defined semantics. -/
theorem full_zero_rows (lay : Layout W p q a 0 n) (input : Initial p q a D X₀ y₀ s)
    (pos : 0 < D) (den : bits D ≤ (W.env 0).width) (wide : 3 ≤ W.width) :
    Runs W fullText s (fullTicks 0 n) (fullWrites p a 0 n) (Complete p q a D X₀ y₀) := by
  have sep : Disjoint (rg q ((n+1)*0)) (rg p ((n+1)*0)) := by simp
  have cuts : GramRAM.AtCuts W X₀ y₀ := by
    intro i
    refine ⟨1,⟨fun _ j => Fin.elim0 j,fun j => Fin.elim0 j⟩,⟨?_,fun _ j => Fin.elim0 j,
      fun j => Fin.elim0 j⟩,wide⟩
    rw [← scale_at_cut X₀ y₀ i.isLt.le]
    obtain ⟨l,hl⟩ := i
    cases l with
    | zero => exact (by decide : bits (1 : ℤ) ≤ 1)
    | succ l =>
      rw [GramInteger.scale,empty_dot]
      decide
  obtain ⟨_,path,out⟩ := full_of_cuts lay sep input (w := 0)
    ⟨fun _ i => Fin.elim0 i,fun i => Fin.elim0 i⟩ (Nat.zero_le _) cuts (empty_size pos den)
  exact path.runs out

end NoCoordinates
#print axioms zero_columns
#print axioms full_zero_columns
#print axioms zero_rows
#print axioms full_zero_rows
end CVPRelease.CacheRAM
