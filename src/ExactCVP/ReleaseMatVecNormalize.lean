import ExactCVP.ReleaseMatVecScale
import ExactCVP.ReleaseNetTape

/-! # Exact agreement with primitive, sign-canonical coordinates -/

namespace CVPRelease.MatVec

open LinftySVP.Algorithm (bits Memory Program State run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge
open scoped Matrix

open GDD.External.SD16 CvprFasterSVP.GDD26

variable {W : Window} {s u : Memory} {p q r m n w B k : ℕ} {a e : ℤ} {v : Vec m}

/-- Dividing by the nonnegative gcd preserves the first nonzero position
and its sign. This also covers the empty vector. -/
theorem scaled_eq (sign : Sign v 0 e) (a : ℤ) :
    scaled (a*e) v = Forced.scale a (coreCoords v) := by
  let y := primitiveCoeffs v
  have factor (i : Fin m) : v i = (tailGcd v 0 : ℤ) * y i := by
    rw [tailGcd_end]
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (gcd_smul_primitiveCoeffs v) i
  have div (i : Fin m) : v i / (tailGcd v 0 : ℤ) = y i := by
    rw [tailGcd_end]
    rfl
  have norm : coreCoords v = fun i => e * y i := by
    unfold coreCoords
    change (match firstNonzero y with
      | none => y
      | some j => if y j < 0 then -y else y) = _
    cases he : firstNonzero y with
    | none =>
      have hz := firstNonzero_eq_none_iff.mp he
      simp [hz]
      rfl
    | some j =>
      obtain ⟨nz, small⟩ := firstNonzero_eq_some_iff.mp he
      have vj : v j ≠ 0 := by
        intro h
        apply nz
        rw [← div j, h, Int.zero_ediv]
      have pos : 0 < (tailGcd v 0 : ℤ) := by
        have : (tailGcd v 0 : ℤ) ≠ 0 := fun z => vj (by rw [factor j, z, zero_mul])
        omega
      have dir := sign.first j (Nat.zero_le _) vj (fun i _ hi => by
        rw [factor i, small i hi, mul_zero])
      have iff : v j < 0 ↔ y j < 0 := by
        rw [factor j]
        exact ⟨fun h => neg_of_mul_neg_right h pos.le, mul_neg_of_pos_of_neg pos⟩
      simp only [iff] at dir
      funext i
      by_cases h : y j < 0 <;> simp [dir, h]
  funext i
  simp only [scaled, Forced.scale, norm, div, mul_assoc]

def normTicks (m B : ℕ) := 51*m + 19 + 12*B

theorem normalize_exact (lay : Layout W p q r m n) (rows : s 210 = (m : ℤ))
    (base : s 214 = (r : ℤ)) (fac : s 215 = a)
    (row : RowAt s r v) (hv : Fits B v) (ha : bits a ≤ w)
    (width : w+B ≤ (W.env 0).width) :
    ∃ u k, ExactRun W normalizeText s u k (loopWrites r m) ∧ k ≤ normTicks m B ∧
      RowAt u r (Forced.scale a (coreCoords v)) ∧ Fits (w+B) (Forced.scale a (coreCoords v)) := by
  obtain ⟨t, l, scan, h, hl⟩ := gather_exact lay rows base row hv (by omega)
  have pre := scan.enlarge (show controlWrites ⊆ loopWrites r m from Finset.subset_union_left)
  have room := lay.room
  have w22 : bits (t 22) ≤ (W.env 0).width := by
    rw [h.gcd]
    exact (tailGcd_bits hv _).trans (by omega)
  have cost : Fits (w+B) (Forced.scale a (coreCoords v)) := by
    rw [← scaled_eq h.sign]
    exact scaled_bits ((sign_bits h.sign a).trans_le ha) hv
  by_cases on : 0 < t 22
  · obtain ⟨u, pass, data⟩ := scale_exact lay ((scan.frame 210 (by decide)).trans rows)
      ((scan.frame 215 (by decide)).trans fac) h hv ha width
    have safe : safeBlock W clearGcd u := by
      have wz : bits (0 : ℤ) ≤ (W.env 0).width := Nat.zero_le _
      simp [clearGcd, safeBlock, safeOp, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.instruction, operands,
        memoryAddresses, wz]
      omega
    have wr : writesIn controlWrites clearGcd u := by
      simp [clearGcd, writesIn, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.writeAddress, mem_controlWrites]
    have clear := ExactRun.ofBlock clearGcd safe wr
    have body := pass.seq (clear.enlarge Finset.subset_union_left)
    have reset : evalBlock clearGcd u 22 = 0 := by
      simp [clearGcd, evalBlock, Named.Op.lower, LinftySVP.Algorithm.Structured.Op.eval]
    have loop := once (r := 22) room (loop_ctrl r m) on w22 body reset
    refine ⟨_, _, pre.seq loop, ?_, ?_, cost⟩
    · unfold normTicks
      rw [show clearGcd.length = 1 from rfl]
      omega
    · rw [scaled_eq h.sign] at data
      exact keep_row lay.outputHigh data (clear.frame.update (by decide) 1)
  · have loop := stopped (r := 22) (t := .seq scalePass (block clearGcd)) room
      (loop_ctrl r m) on w22
    have eq : (tailGcd v 0 : ℤ) = 0 := by rw [h.gcd] at on; omega
    rw [tailGcd_end] at eq
    have zero : v = 0 := funext fun i => Finset.gcd_eq_zero_iff.mp eq i (Finset.mem_univ i)
    refine ⟨_, _, pre.seq loop, by unfold normTicks; omega, ?_, cost⟩
    have same := (h.ctrl lay.outputHigh).data
    rw [zero, Forced.coreCoords_zero, Forced.scale_eq, smul_zero]
    exact zero ▸ same

#print axioms scaled_eq
#print axioms normalize_exact

end CVPRelease.MatVec
