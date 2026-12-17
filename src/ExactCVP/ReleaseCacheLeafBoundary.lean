import ExactCVP.ReleaseCacheLeafTapes

/-! # Empty prefix and a noncanonical, nonempty signed example -/

namespace CVPRelease.CacheLeaf.Boundary

open LinftySVP.Algorithm (Memory Program State run init)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVP.BinaryFiber RationalChart
open GramRebase (Represents cache)
open EndLeaf (Request)
open EndLeaf.Boundary (three host host_at)
open LeafBatch.Boundary (timeout later timeout_value later_value)
open LeafPorts.Boundary (three_full three_stride)
open CVPRelease.Flow (Exit)

/-- At a zero cut even the two destinations are unchanged throughout
the deterministic run. There is still a genuine scalar stride. -/
theorem zero_cut {d r m k : ℕ} {D : ℤ} {X : GramCore.Data m (15*d+r)}
    {y : GramCore.Column m} {q : Request d r m 0} {P : Program} {z : State}
    {a : LeafPorts.Bases} {s : ShearRAM.Pointers} {v : VarianceRAM.Bases}
    (rep : Represents X y D q.A q.t) (full : LinearIndependent ℚ q.A.col)
    (b : Layout q a s v) (h : Input (cache D X y) q a k s v z.mem)
    (live : z.halted = false) (code : At P z.pc (fragment ctl (lowered prelude) z.pc)) :
    let C := cache D X y
    ticks C q = 27 ∧
    ∃ w j, Execution C q a k s v P z w j ∧ j ≤ 27 ∧ run P j z = PMF.pure w ∧
      w.mem 212 = 0 ∧ w.mem 213 = 0 ∧ w.mem 254 = (LeafPorts.stride q : ℤ) ∧
      ∀ i ≤ j, ∀ u ∈ (run P i z).support, ∀ l, 256 < l → u.mem l = z.mem l := by
  intro C
  have bound : ticks C q = 27 := by rw [ticks_eq]; simp
  obtain ⟨w, j, e⟩ := placed rep full b h live code
  have width : q.base.leaf.w = 0 := rfl
  have total : w.mem 213 = ((0 * LeafPorts.stride q : ℕ) : ℤ) := e.ready.scan.total
  rw [zero_mul, Nat.cast_zero] at total
  refine ⟨bound, w, j, e, e.paid.count.trans_eq bound, e.paid.returned,
    by rw [e.ready.scan.peak, width, Nat.cast_zero], total, e.ready.scan.stride, ?_⟩
  intro i hi u hu l high
  apply e.paid.during hi hu
  rw [writes, Finset.mem_union, ShearRAM.batchWrites, ShearRAM.mem_footprint,
    LeafPorts.cacheWrites, Finset.mem_union, Finset.mem_singleton, VarianceRAM.mem_writes]
  omega

/-- The left block of the shear is empty, while the upper bidiagonal
three-column basis and its reverse prefix are nonempty. -/
def X : GramCore.Data 3 (15*0+3) :=
  fun j i => if i.val = j.val ∨ i.val+1 = j.val then 3 else 0

def y : GramCore.Column 3 := fun _ => 0
def C := cache 3 X y

theorem represents : Represents X y 3 three.A three.t := by
  refine ⟨by decide, fun j => ?_, ?_⟩
  · funext i
    rw [GramCore.basis_col, ← GramInteger.cast_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
    change (X j i : ℚ) = (↑(3 : ℤ) : ℚ) * CenterBits.testBasis i j
    simp only [X, CenterBits.testBasis, Exact.integer_eq, Exact.zero_eq]
    split <;> norm_num
  · funext i
    change GramCore.cast y i = (↑(3 : ℤ) : ℚ) * Exact.zero
    rw [← GramInteger.cast_apply, Exact.zero_eq]
    simp [y]

/-- The machine reduces 9/9 in both passes. In particular the raw scale
differs from the one selected by the canonical preparation. -/
theorem factor :
    C.denominator = 3 ∧ (LevelReuse.prepare three.A three.t).denominator = 1 ∧
    C.entries 0 0 = 9 ∧ C.entries 0 1 = 9 ∧
    (fields C three).num 0 = 9 ∧ (fields C three).den 0 = 9 ∧
    (fields C three).fieldBits = 4 ∧ (fields C three).peak 1 = 1 := by
  decide

theorem empty_shear :
    three.base.leaf.problem.rows = [0,1,0,1,1,1,0,1] ∧
    three.base.leaf.problem.widths = [1,1] ∧
    C.denominator ≠ (LevelReuse.prepare three.A three.t).denominator := by
  obtain ⟨rows, widths⟩ := arrays represents three_full
  rw [← rows, ← widths, factor.1, factor.2.1]
  decide

theorem exhausted :
    failures three [timeout, later] = [true, false] := by
  have front : (three.withTape timeout).leaf.batch.failure = true := by
    change (PickRow.Boundary.test PickRow.Boundary.timeout).batch.failure = true
    rw [PickRow.Boundary.batch_eq]
    decide
  have back : (three.withTape later).leaf.batch.failure = false := by
    have eq : (three.withTape later).leaf = PickRow.Boundary.test PickRow.Boundary.later :=
      EndLeaf.Boundary.later_eq
    rw [eq]
    rw [PickRow.Boundary.batch_eq]
    decide
  exact congrArg₂ List.cons front (congrArg (fun b => [b]) back)

#print axioms zero_cut
#print axioms represents
#print axioms factor
#print axioms empty_shear
#print axioms exhausted

end CVPRelease.CacheLeaf.Boundary
