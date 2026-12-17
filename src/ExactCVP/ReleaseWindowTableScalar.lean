import ExactCVP.ReleaseWindowTableArrays

/-! # The count width, precision rank and actual signed variance -/

namespace CVPRelease.WindowTable

open LinftySVP.Algorithm (Memory bits addressBits State Program run instructionCost space)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (projected scale)
open Spec (Basis Coeff)
open WeightJoin (targetBase rowBase scoreBase precision)

open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)
open ColumnRAM (env_width)

variable {W : Window} {u v : Memory} {N n₀ B : ℕ} {x y : ℤ} {Q : ℚ}

def scalarWrites : Finset ℕ :=
  {20} ∪ (Setup.loopWrites ∪ ({20,21,22,235} ∪ (temps ∪ {217,218})))

theorem mem_scalar {i : ℕ} : i ∈ scalarWrites ↔
    (20 ≤ i ∧ i < 200) ∨ i = 256 ∨ i = 235 ∨ i = 217 ∨ i = 218 := by
  simp only [scalarWrites, Setup.loopWrites, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_insert, mem_temps]
  omega

theorem count_run (room : 256 < W.hi) (hw : N.size ≤ W.width)
    (zero : v 217 = 0) (len : v 233 = ↑N) :
    Runs W (block countOps) v 1 {20} (fun u => u 20 = ↑N) := by
  have wn : addressBits N ≤ (W.env 0).width := hw.trans (env_width _)
  refine Runs.block countOps ?_ ?_ ?_
  · simp [countOps, safeBlock, safeOp, Named.Op.lower, instruction, operands,
      memoryAddresses, zero, len, wn]
    omega
  · simp [countOps, writesIn, Named.Op.lower, writeAddress]
  · simp [countOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply, zero, len]

theorem precision_run (room : 256 < W.hi) (rank : v 245 = ↑n₀)
    (len : v 21 = ↑N.size) (zero : v 217 = 0) (num : v 56 = x) (den : v 57 = y)
    (wx : bits x ≤ W.width) (wy : bits y ≤ W.width)
    (wide : N.size + n₀ + n₀*n₀ + n₀^3 + 3 ≤ W.width) :
    Runs W (block precisionOps) v 7 {20,21,22,235} (fun u =>
      u 235 = ↑(precision N n₀) ∧ u 20 = x ∧ u 21 = y) := by
  have ew := env_width W
  have wn : addressBits n₀ ≤ (W.env 0).width := (Setup.size_self _).trans (by omega)
  have wl : addressBits N.size ≤ (W.env 0).width := (Setup.size_self _).trans (by omega)
  have ws : bits ((n₀ : ℤ)*n₀) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul]
    exact (Setup.size_self _).trans (by omega)
  have wc : bits ((n₀ : ℤ)*n₀*n₀) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_mul]
    rw [pow_succ, pow_two] at wide
    exact (Setup.size_self _).trans (by omega)
  have wt : bits ((N.size : ℤ) + (n₀ : ℤ)*n₀*n₀) ≤ (W.env 0).width := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add]
    rw [pow_succ, pow_two] at wide
    exact (Setup.size_self _).trans (by omega)
  have three : bits (3 : ℤ) ≤ (W.env 0).width := (show bits (3 : ℤ) ≤ 3 by decide).trans (by omega)
  refine Runs.block precisionOps ?_ ?_ ⟨?_,?_,?_⟩
  · simp [precisionOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, rank, len, zero, num, den, wn, wl, ws, wc, wt,
      three, wx.trans ew, wy.trans ew]
    omega
  · simp [precisionOps, writesIn, Named.Op.lower, writeAddress]
  all_goals simp [precisionOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    rank, len, zero, num, den, precision, ScalarBounds.bits_eq_size, Nat.pow_succ, pow_two]

theorem export_run (room : 256 < W.hi) (zero : v 217 = 0)
    (num : v 20 = Q.num) (den : v 21 = ↑Q.den)
    (wx : bits Q.num ≤ (W.env 0).width) (wy : bits (Q.den : ℤ) ≤ (W.env 0).width) :
    Runs W (block exportOps) v 2 {217,218} (fun u =>
      u 217 = Q.num ∧ u 218 = ↑Q.den) := by
  have wd : addressBits Q.den ≤ (W.env 0).width := wy
  refine Runs.block exportOps ?_ ?_ ⟨?_,?_⟩
  · simp [exportOps, safeBlock, safeOp, Named.Op.lower, instruction, eval, operands,
      memoryAddresses, Finsupp.update_apply, zero, num, den, wx, wd]
    omega
  · simp [exportOps, writesIn, Named.Op.lower, writeAddress]
  all_goals simp [exportOps, evalBlock, Named.Op.lower, eval, Finsupp.update_apply,
    zero, num, den]

/-- The rational fields required by WeightJoin are produced by the Euclidean
machine routine. Either sign of the input denominator is supported. -/
theorem scalar_run (room : 256 < W.hi) (zero : v 217 = 0) (len : v 233 = ↑N)
    (rank : v 245 = ↑n₀) (num : v 56 = x) (den : v 57 = y)
    (wx : bits x ≤ B) (wy : bits y ≤ B) (pos : 1 ≤ B)
    (wide : B + N.size + n₀ + n₀*n₀ + n₀^3 + 3 ≤ W.width) :
    let q : ℚ := (x : ℚ) / y
    Runs W scalarText v (scalarTicks N B) scalarWrites (fun u =>
      u 235 = ↑(precision N n₀) ∧ u 217 = q.num ∧ u 218 = ↑q.den ∧ ScalarBounds.ratBits q ≤ B) := by
  intro q
  have ew := env_width W
  have wb : B ≤ W.width := by omega
  unfold scalarText scalarTicks scalarWrites
  apply (count_run room (by omega) zero len).seq
  intro a fr count
  apply (Setup.size_run room (by omega) (by omega) count).seq
  intro b fs size
  have same (j : ℕ) (lo : 22 < j) (hi : j < 256) : b j = v j :=
    (fs j (by simp only [Setup.loopWrites, Finset.mem_insert, Finset.mem_singleton]; omega)).trans
    (fr j (by simp only [Finset.mem_singleton]; omega))
  have z := (same 217 (by decide) (by decide)).trans zero
  apply (precision_run room ((same 245 (by decide) (by decide)).trans rank) size z
    ((same 56 (by decide) (by decide)).trans num) ((same 57 (by decide) (by decide)).trans den)
    (wx.trans wb) (wy.trans wb) (by omega)).seq
  rintro d fd ⟨prec, mx, my⟩
  obtain ⟨e, j, path, bound, nx, ny, bx, by'⟩ := RSA.RAM.Lib.Scalar.normCore_run x y B
    mx my room wx wy pos (wb.trans ew)
  rw [nx] at bx
  rw [ny] at by'
  have ze := (path.frame 217 (by simp)).trans ((fd 217 (by decide)).trans z)
  have pe := (path.frame 235 (by simp)).trans prec
  have last := export_run room ze nx ny (bx.trans (wb.trans ew)) (by'.trans (wb.trans ew))
  obtain ⟨u, i, tail, hi, ⟨hn, hd⟩, fu, pre⟩ := last
  have norm : Edge.ExactRun W RSA.RAM.Lib.Scalar.normCore d e j temps :=
    ⟨path.steps, path.frame, path.prefixIn⟩
  have out : Edge.ExactRun W (block exportOps) e u i {217,218} := ⟨tail, fu, pre⟩
  have whole := chain norm out
  exact ⟨u, j+i, whole.steps, Nat.add_le_add bound hi,
    ⟨(fu 235 (by decide)).trans pe, hn, hd, ScalarBounds.ratBits_le.mpr ⟨bx, by'⟩⟩,
    whole.frame, whole.writes⟩

#print axioms count_run
#print axioms precision_run
#print axioms export_run
#print axioms scalar_run

end CVPRelease.WindowTable
