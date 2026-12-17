import ExactCVP.ReleaseChartPackWidths

/-! # Reuse after caller scratch and descriptors have changed -/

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

open GramRebase (Represents cache)
open EndLeaf (Request)

variable {m : ℕ} {D : ℤ} {X : GramCore.Data m (15*d+r)} {t : GramCore.Column m}
  {q : Request d r m c}

/-- The part needed by future trees. All other words, including 113 and
the temporary shear diagonal, may be overwritten after publication. -/
structure Shared (a : Plan d r c) (C : Cache (15*d+r)) (s : Memory) : Prop
    extends Copied a C s where
  base : s 155 = (a.F : ℤ)
  ptr : s 157 = (a.pairs : ℤ)
  stride : s 158 = (a.stride C : ℤ)
  pairs : WordsAt s a.pairs (pairWords a C)
  peak : (a.fields C).peak c ≤ 4*a.H C+1

def retained (a : Plan d r c) :=
  ({155,157,158} : Finset ℕ) ∪ rg a.F (c*(15*d+r)+c) ∪ rg a.pairs (2*c)

theorem mem_retained {i : ℕ} : i ∈ retained a ↔
    i = 155 ∨ i = 157 ∨ i = 158 ∨ (a.F ≤ i ∧ i < a.delta) ∨ (a.pairs ≤ i ∧ i < a.next) := by
  simp only [retained,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    mem_rg,Plan.next,Plan.delta,Plan.target]
  omega

theorem Output.shared (h : Output a C s) : Shared a C s :=
  ⟨h.toCopied,h.base,h.ptr,h.stride,h.pairs,h.scan.prog.small⟩

theorem Shared.keep (h : Shared a C s) (eq : ∀ i ∈ retained a, u i = s i) : Shared a C u := by
  refine ⟨⟨fun i => (eq _ ?_).trans (h.lines i),fun i => (eq _ ?_).trans (h.targets i)⟩,
    (eq _ (mem_retained.mpr (.inl rfl))).trans h.base,
    (eq _ (mem_retained.mpr (.inr (.inl rfl)))).trans h.ptr,
    (eq _ (mem_retained.mpr (.inr (.inr (.inl rfl))))).trans h.stride,?_,h.peak⟩
  · have := lt_of_lt_of_eq i.isLt (ShearRAM.matrix_length _)
    rw [mem_retained,Plan.delta,Plan.target]
    omega
  · have : i.val < c := lt_of_lt_of_eq i.isLt (by rw [vw,List.length_ofFn])
    rw [mem_retained,Plan.delta]
    have : a.F ≤ a.target := Nat.le_add_right ..
    omega
  · have data := h.pairs
    rw [pairWords,ShearRAM.words_rows _ (stride:=2) (fun _ => rfl)] at data ⊢
    intro i j
    have hj : j.val < 2 := j.isLt
    refine (eq _ ?_).trans (data i j)
    rw [mem_retained,Plan.next]
    omega

theorem Shared.frame {E : Finset ℕ} (h : Shared a C s)
    (fr : SameOutside E s u) (sep : Disjoint E (retained a)) : Shared a C u :=
  h.keep fun _ hi => fr _ (Finset.disjoint_right.mp sep hi)

/-- Entailment with no conditions on the new caller's working registers. -/
theorem Shared.request (h : Shared a (cache D X t) s) (b : Compatible a D X t q) :
    let B := cache D X t
    WordsAt s a.F (zm (ShearRAM.cacheLines B q.hk)) ∧
    WordsAt s a.target (vw (ShearRAM.cacheTargets B q.hk)) ∧
    WordsAt s a.pairs q.base.leaf.problem.widths ∧
    (∀ i : Fin c, WordsAt s (a.pairs+2*i.val)
      (qw (RationalChart.levelWidthSq q.A q.M q.J q.hk q.base.variance i))) ∧
    s 158 = (LeafPorts.stride q : ℤ) ∧ q.base.leaf.w ≤ 4*a.H B+1 ∧
    ShearRAM.tableWords B (Shear.T q.M q.J) q.hk = q.base.leaf.problem.rows := by
  obtain ⟨widths,table⟩ := b.words
  rw [b.level] at table
  refine ⟨h.lines,h.targets,widths ▸ h.pairs,?_,h.stride.trans (congrArg Nat.cast b.stride),
    b.peak.ge.trans h.peak,table⟩
  have data := h.pairs
  rw [pairWords,ShearRAM.words_rows _ (stride:=2) (fun _ => rfl)] at data
  intro i
  rw [← CacheLeaf.fields_q b.rep b.full q.M q.J q.hk q.base.variance]
  have hi := data i
  rw [Nat.mul_comm,b.fields] at hi
  exact hi

theorem Compatible.positive (b : Compatible a D X t q) (pos : 0 < a.Q) (i : Fin c) :
    0 < (a.fields (cache D X t)).q i := by
  have qpos : 0 < q.base.variance := b.variance ▸ pos
  obtain ⟨scale,prior,_,_,den⟩ :=
    CacheLeaf.fields_positive b.rep b.full q.M q.J q.hk q.base.variance i
  rw [b.fields,VarianceRAM.Data.q_eq]
  have num : 0 < (CacheLeaf.fields (cache D X t) q).num i := by
    exact mul_pos (mul_pos (mul_pos (Rat.num_pos.mpr qpos) prior) scale) scale
  exact div_pos (Int.cast_pos.mpr num) (Int.cast_pos.mpr den)

/-- A bound usable before the exact cache, variance words and placement
are known. Unrelated old memory never enters either polynomial. -/
theorem Execution.uniform {P : Program} {z y : State} {k w b f p : ℕ}
    (e : Execution a C P z y k)
    (flat : Edge.RegionFits z.mem a.g (CacheRAM.cells (15*d+r)) w)
    (num : bits (z.mem 212) ≤ b) (den : bits (z.mem 213) ≤ b)
    (cursor : bits (z.mem 113) ≤ f) (site : addressBits z.pc ≤ p) :
    let l := 15*d+r
    let B := 2*b+1
    let T := timeBudget l a.nOrig a.J B (2*w) f p
    k ≤ stepBudget l a.J B (2*w) ∧ y.time ≤ z.time + T ∧
    FlagImage.Local P z y T ∧ Edge.RegionFits y.mem a.F (c*l+4*c) (4*(2*w+B+a.J+16)+1) := by
  intro l B T
  rw [e.input.num] at num
  rw [e.input.den] at den
  rw [e.input.cursor,Setup.bits_nat] at cursor
  have wC := cache_meter e.input.cache flat
  have wB : a.rawBits ≤ B := by
    rw [Plan.rawBits,ScalarBounds.bits_eq_size,ScalarBounds.bits_eq_size]
    exact Nat.add_le_add_right ((Nat.add_le_add num den).trans_eq (two_mul b).symm) _
  have wP : z.pc.size ≤ p := site
  have clock : stepBudget l a.J a.rawBits (cacheBits C) ≤ stepBudget l a.J B (2*w) := by
    unfold stepBudget
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))
  have rate : a.cost C z.pc ≤ T := by
    rw [Plan.cost,ScalarBounds.bits_eq_size,ScalarBounds.bits_eq_size]
    apply Nat.mul_le_mul _ clock
    unfold priceBudget addrBudget widthBudget
    dsimp only [l]
    exact Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) 2)
  obtain ⟨count,time,loc⟩ := e.polynomial
  have paid := time.trans (Nat.add_le_add_left rate _)
  obtain ⟨i,hi,path⟩ := loc.run
  refine ⟨count.trans clock,paid,⟨⟨i,hi.trans rate,path⟩,paid,loc.live⟩,?_⟩
  exact fun j hj => (e.output.region j hj).trans (by unfold Plan.H; omega)

#print axioms Execution.uniform
#print axioms Shared.frame
#print axioms Shared.request
#print axioms Compatible.positive

end CVPRelease.ChartPack
