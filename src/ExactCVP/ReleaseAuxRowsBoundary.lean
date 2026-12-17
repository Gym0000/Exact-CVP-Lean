import ExactCVP.ReleaseAuxRowsInput

/-! # Empty cuts, rank zero and a signed noncanonical chart -/

namespace CVPRelease.AuxRows

open LinftySVP.Algorithm (Memory State Program bits addressBits run space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber (Maps)
open EndLeaf (Request)
open GramRebase (Represents cache)
open ShearRAM (rowLen batchText batchTicks batchWrites)

open LinftySVP.Algorithm (init)
open EndLeaf.Boundary (host host_at)
open RationalChart.Exact (integer)

namespace Boundary

/-- Even with no requested rows, the matrix is produced by the same
materializer. The returned row interval is empty after its diagonal. -/
theorem zero_cut {r m j src F : ℕ} {D : ℤ} {X : GramCore.Data m (15*0+r)}
    {y : GramCore.Column m} {q : Request 0 r m 0} {s : State} {P : Program}
    (level : q.J = j+1) (rep : Represents X y D q.A q.t)
    (full : LinearIndependent ℚ q.A.col) (high : 257 < src) (room : src ≤ F)
    (lev : s.mem 102 = j) (free : s.mem 113 = F) (rank : s.mem 153 = r)
    (base : s.mem 155 = src) (cut : s.mem 156 = 0)
    (live : s.halted = false) (site : At P s.pc (image s.pc)) :
    let n := 15*0+r
    ∃ z k, Execution (cache D X y) q src F P s z k ∧
      run P k s = PMF.pure z ∧ WordsAt z.mem F (zm (Shear.T q.M q.J)) ∧
      z.mem 155 = (dst n F : ℤ) ∧ z.mem 113 = (dst n F : ℤ) ∧
      (∀ i ≤ k, ∀ x ∈ (run P i s).support, ∀ l ≥ dst n F, x.mem l = s.mem l) := by
  intro n
  have entry : Input (cache D X y) q.hk j src F s.mem := by
    refine ⟨⟨high,by simpa using room,?_,?_⟩,lev,free,by simpa using rank,base,cut⟩
    · simp [zm, wordsAt_nil]
    · simp [vw, wordsAt_nil]
  obtain ⟨z,k,e⟩ := placed rfl level rep full entry live site
  have last : next n 0 F = dst n F := by simp [next]
  refine ⟨z,k,e,e.paid.returned,e.result.matrix,e.result.base,
    e.result.free.trans (congrArg Nat.cast last),?_⟩
  intro i hi x hx l hl
  exact (frame e.zero entry.front (e.paid.during hi hx)).tail l (last.le.trans hl)

/-- No high cell changes even transiently. The level is unrestricted
and the doubling loop can outlast the entire data address range. -/
theorem empty (old : Memory) (j pc clock peak : ℕ) (tail : Program) :
    let q := {LeafBatch.Boundary.rankZero with J := j+1}
    let X : GramCore.Data 0 (15*0+0) := fun _ _ => 0
    let y : GramCore.Column 0 := fun _ => 0
    let C := cache 7 X y
    let P := host pc text tail
    ∃ u, Input C q.hk j 258 258 u ∧
      let s := {init u with pc := pc, time := clock, peak := peak}
      ∃ z k, Execution C q 258 258 P s z k ∧ run P k s = PMF.pure z ∧
        z.pc = pc+221 ∧ z.mem 155 = 258 ∧ z.mem 113 = 258 ∧
        ForHeaders q 258 z.mem ∧
        ∀ i ≤ k, ∀ x ∈ (run P i s).support, ∀ a ≥ 257, x.mem a = old a := by
  intro q X y C P
  have rep : Represents X y 7 q.A q.t :=
    ⟨by decide,fun i => Fin.elim0 i,funext fun i => Fin.elim0 i⟩
  have full : LinearIndependent ℚ q.A.col :=
    Fintype.linearIndependent_iff.mpr fun _ _ i => Fin.elim0 i
  obtain ⟨u,entry,fr,_⟩ := packed_input C q.hk j (src := 258) (F := 258)
    (by decide) (by decide) old
  refine ⟨u,entry,?_⟩
  intro s
  obtain ⟨z,k,e⟩ := placed (q := q) (s := s) rfl rfl rep full entry rfl (host_at pc text tail)
  refine ⟨z,k,e,e.paid.returned,e.paid.pc,e.result.base,e.result.free,e.result.headers rfl,?_⟩
  intro i hi x hx a ha
  refine (e.paid.during hi hx a ?_).trans (fr a ?_)
  · rw [mem_writes rfl]
    change ¬(_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ (258 ≤ a ∧ a < 258))
    omega
  · simp only [registers, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_rg]
    omega

/-- Upper bidiagonal columns with target (-1/2, 2/3, 0). A common
scale of 12 is deliberately larger than the canonical product. -/
def signed : Request 0 3 3 2 :=
  ⟨CenterBits.testBasis,by decide,![-1/2, 2/3, 0],integer 1,3,0,19,
    [fun _ => 0],by decide,CenterBits.testKey⟩

def X : GramCore.Data 3 (15*0+3) :=
  fun j i => if i.val = j.val ∨ i.val+1 = j.val then 12 else 0

def y : GramCore.Column 3 := ![-6,8,0]
def C := cache 12 X y

theorem represents : Represents X y 12 signed.A signed.t := by
  refine ⟨by decide, fun j => ?_, ?_⟩
  · funext i
    rw [GramCore.basis_col, ← GramInteger.cast_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
    change (X j i : ℚ) = (↑(12 : ℤ) : ℚ) * CenterBits.testBasis i j
    simp only [X, CenterBits.testBasis, RationalChart.Exact.integer_eq, RationalChart.Exact.zero_eq]
    split <;> norm_num
  · funext i
    rw [← GramInteger.cast_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> norm_num [signed, y]

theorem full : LinearIndependent ℚ signed.A.col := LeafPorts.Boundary.three_full

theorem signed_words :
    C.denominator = 12 ∧ (LevelReuse.prepare signed.A signed.t).denominator = 6 ∧
    integers C signed.hk = [144,144,0,0,20736,20736,-72,13824] ∧
    CacheLeaf.rowBits C signed.hk = 15 ∧
    signed.base.leaf.problem.rows = [2,3,0,1,0,1,1,1, -1,2,0,1,1,1,0,1] := by
  rw [← (CacheLeaf.arrays represents full).1]
  decide +kernel

#print axioms zero_cut
#print axioms empty
#print axioms represents
#print axioms full
#print axioms signed_words

end Boundary
end CVPRelease.AuxRows
