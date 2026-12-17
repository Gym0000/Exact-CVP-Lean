import ExactCVP.ReleaseCleanSetupExact

/-! # Limiting the internal doubling loop for binary scalar inputs

If the public cutoff exceeds the count's binary length in the exponent,
even keeping every occurrence cannot reach that cutoff. In this case the
smaller power also strictly exceeds the count. This transformation affects
only the post-correction size check.
-/

namespace CVPRelease.CleanSetup

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm renaming Memory → Mem, Program → Prog, State → CPU,
  run → execute, bits → bitCount, addressBits → addrBits
open LinftySVP.Algorithm.Structured renaming At → AtPC, fragment → codeAt
open Split (IntTable)
open Spec (Basis Coeff)
open Represent (Scaled Phase phase_run)
open CleanList (representatives)
open LinftySVP.Algorithm.Structured.Op renaming instruction → instr, eval → evalOp,
  writeAddress → opWrite

variable {D : Descriptor} {m n u w L k : ℕ} {W : Window}
  {X : IntTable m n} {V : Fin m → ℤ} {xs : List (Coeff n)}
  {A : Basis m n} {t : Fin m → ℚ} {v y : Mem} {s z : CPU} {P : Prog}

def exponent (D : Descriptor) := D.a + 18*D.d
def limited (D : Descriptor) (u : ℕ) : Descriptor :=
  {D with a := if u.size < exponent D then u.size else D.a,
          d := if u.size < exponent D then 0 else D.d}

theorem limited_exp (D : Descriptor) (u : ℕ) :
    exponent (limited D u) = min (exponent D) u.size := by
  by_cases h : u.size < exponent D
  · rw [min_eq_right h.le]
    simp only [limited, ite_eq_left h]
    simp [exponent]
  · rw [min_eq_left (le_of_not_gt h)]
    simp only [limited, ite_eq_right h]

theorem High.limitedHigh (h : High D u m n) : High (limited D u) u m n :=
  ⟨h.xHigh, h.vHigh, h.sHigh, h.xEnd, h.vEnd, h.sEnd⟩

theorem raw_le (scale : Scaled A t D.e X V) (xs : List (Coeff n)) :
    (rawRows D A t xs).length ≤ xs.length := by
  apply Nat.le_trans _ (CleanJoint.winner_count (c := params D xs.length n) scale xs)
  unfold rawRows CleanList.trim
  split
  · exact Nat.zero_le _
  · exact List.length_filter_le ..

theorem limited_answer (scale : Scaled A t D.e X V) (xs : List (Coeff n)) :
    answer (limited D xs.length) A t xs = answer D A t xs := by
  have lt : xs.length < 2^xs.length.size := Nat.size_le.mp le_rfl
  have small := (raw_le scale xs).trans lt.le
  let ys := rawRows D A t xs
  change (if ys.length ≤ 2^exponent (limited D xs.length) then ys else []) =
    (if ys.length ≤ 2^exponent D then ys else [])
  rw [limited_exp]
  rcases le_total (exponent D) xs.length.size with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, ite_eq_left small, ite_eq_left (small.trans (Nat.pow_le_pow_right (by decide) h))]

def gateWidth (D : Descriptor) (u : ℕ) := D.a.size + D.d.size + u.size + 8

theorem size_start (room : 256 < W.hi) (count : u ≤ W.hi) (val : v 107 = (u : ℤ)) :
    Runs W (block sizeOps) v 2 ({20,23} : Finset ℕ) (fun y => y 20 = (u : ℤ)) := by
  have wo : bitCount (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have wu : addrBits u ≤ (W.env 0).width := address_word count
  refine Runs.block sizeOps ?_ ?_ ?_
  · simp [sizeOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, val, wo, wu]
    omega
  · simp [sizeOps, writesIn, Named.Op.lower, opWrite]
  · simp [sizeOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply, val]

def difference (D : Descriptor) (u : ℕ) : ℤ := (D.a : ℤ) + D.d*18 - u.size

theorem test_run (room : 256 < W.hi) (wide : gateWidth D u ≤ W.width)
    (va : v 130 = (D.a : ℤ)) (vd : v 131 = (D.d : ℤ)) (vs : v 21 = (u.size : ℤ)) :
    Runs W (block testOps) v 4 ({22} : Finset ℕ) (fun y =>
      y 22 = difference D u ∧ bitCount (y 22) ≤ (W.env 0).width) := by
  let b := D.a.size + D.d.size + u.size + 5
  have big : b + 2 ≤ (W.env 0).width := by
    unfold b
    unfold gateWidth at wide
    simp only [Window.env]
    omega
  have aa : bitCount (D.a : ℤ) ≤ b := show D.a.size ≤ b by unfold b; omega
  have dd : bitCount (D.d : ℤ) + 5 ≤ b := show D.d.size + 5 ≤ b by unfold b; omega
  have ss : bitCount (u.size : ℤ) ≤ b := (Setup.size_self u.size).trans (by unfold b; omega)
  have prod : bitCount ((D.d : ℤ)*18) ≤ b := (bits_mul_bound _ _).trans dd
  have sum := bits_add_bound _ _ aa prod
  have diff := bits_sub_bound _ _ sum (ss.trans (Nat.le_succ b))
  have wa : addrBits D.a ≤ (W.env 0).width := aa.trans (by omega)
  have wd : addrBits D.d ≤ (W.env 0).width := le_trans (Nat.le_add_right ..) (dd.trans (by omega))
  have ws : addrBits u.size ≤ (W.env 0).width := ss.trans (by omega)
  have wc : bitCount (18 : ℤ) ≤ (W.env 0).width := show 5 ≤ _ by omega
  have wp := prod.trans (show b ≤ (W.env 0).width by omega)
  have wt := sum.trans (show b+1 ≤ (W.env 0).width by omega)
  refine Runs.block testOps ?_ ?_ ?_
  · simp [testOps, safeBlock, safeOp, Named.Op.lower, instr, evalOp, operands,
      memoryAddresses, Finsupp.update_apply, va, vd, vs, wc, wa, wd, ws, wp, wt]
    omega
  · simp [testOps, writesIn, Named.Op.lower, opWrite]
  · simp only [testOps, evalBlock, Named.Op.lower, evalOp, Finsupp.update_apply,
      bank_address_zero]
    norm_num [va, vd, vs, difference]
    exact diff.trans big

#print axioms limited_answer
#print axioms size_start
#print axioms test_run

end CVPRelease.CleanSetup
