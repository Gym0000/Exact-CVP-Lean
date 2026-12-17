import ExactCVP.ReleaseAuxEntryFixture

/-! # Nonminimal denominator, a zero first cut, and a full local cut -/

namespace CVPRelease.AuxEntry

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open GramCore (Data Column)
open GramRebase (Represents cache scale)
open Spec (Basis Coeff)
open PickScan (Fraction)
open ForestArgs (Args emitArgs)
open FlagImage (Local)
open Spine (Frame)
open RationalChart (projectOff)
open CVPBase (gsLengthSq)

namespace Boundary
open WindowStep (testX testY testA testData test_full test_rep test_lengths)
open SpineRAM (front pivot bottom seed small middle large)
open SpineRise (unequalHead unequalSeed unequalValue)
open NextNorm (pack)
open SpineLaw (Rows)

def mixed : Job 2 2 :=
  ⟨testX,testY,3,testA,fun _ => -2,265,274,271,front,pivot,seed,pack middle,
    [fun _ => -7,fun _ => -7,fun _ => 4]⟩

def terminal (xs : Rows bottom.remaining) : Job 2 2 :=
  ⟨testX,testY,3,testA,fun _ => -2,265,272,271,unequalHead,bottom,unequalSeed,pack large,xs⟩

def singleton : Rows bottom.remaining := [fun _ => 0]

theorem mixed_valid : Valid mixed := by
  have a : Spine.Context (gsLengthSq testA) 2 front := by
    rw [test_lengths]
    exact ⟨by decide,by decide,by decide,rfl⟩
  have b : Spine.Context (gsLengthSq testA) 2 pivot := by
    rw [test_lengths]
    exact ⟨by decide,by decide,by decide,rfl⟩
  exact ⟨⟨by decide,by decide⟩,by decide,by decide,test_rep,test_full,a,b,
    ⟨SpineRAM.front_values.1.symm,SpineRAM.front_values.2.1,by decide⟩,
    SpineRAM.seed_value,NextNorm.fraction_value _⟩

theorem terminal_valid (xs : Rows bottom.remaining) : Valid (terminal xs) := by
  have a : Spine.Context (gsLengthSq testA) 2 unequalHead := by
    rw [test_lengths]
    exact ⟨by decide,by decide,by decide,rfl⟩
  have b : Spine.Context (gsLengthSq testA) 2 bottom := by
    rw [test_lengths]
    exact ⟨by decide,by decide,by decide,rfl⟩
  have stop : 271+xs.length*bottom.remaining ≤ 272 := by
    change 271+xs.length*0 ≤ 272
    omega
  exact ⟨⟨by change 265 ≤ 265; decide,by change 265+3*2 ≤ 272; decide⟩,
    by change 265 ≤ 271; decide,stop,test_rep,test_full,a,b,
    ⟨SpineRise.unequal_row.2.1.symm,SpineRise.unequal_row.2.2.1,by change 0 < bottom.cut; decide⟩,
    SpineRise.unequal_value,NextNorm.fraction_value _⟩

theorem mixed_addresses :
    mixed.afterCache = 303 ∧ (ports mixed_valid).table = 313 ∧ (ports mixed_valid).sums = 328 ∧
    (plan mixed_valid).F = 331 ∧ (plan mixed_valid).pairs = 335 ∧ (plan mixed_valid).next = 337 := by
  decide

theorem end_addresses :
    (terminal []).afterCache = 291 ∧ (plan (terminal_valid [])).next = 296 ∧
    (ports (terminal_valid singleton)).sums = 301 ∧
    (plan (terminal_valid singleton)).F = 302 ∧ (plan (terminal_valid singleton)).next = 307 := by
  decide

theorem mixed_chart : mixed.chartWords = [9,-63,-18] := by decide

theorem terminal_chart (xs : Rows bottom.remaining) :
    (terminal xs).chartWords = [860651291502992840196096,-50096498540544] := by
  change (terminal []).chartWords = _
  decide

private theorem width_from_cache {m n : ℕ} {j : Job m n} (ok : Valid j) :
    j.widthSq = fun i =>
      let r := i.castLE j.cut_le
      j.variance / ((j.current.entries r r:ℚ) /
        (j.current.before r * (j.current.denominator:ℚ)^2)) := by
  funext i
  have len := (CacheLeaf.raw ok.projected.1 ok.projected.2 (i.castLE j.cut_le)).2.2.2.1
  refine (RationalChart.levelWidthSq_eq j.basis j.blank j.level j.cut_le j.variance i).trans ?_
  rw [j.identity,Matrix.one_apply_eq,Int.cast_one,one_pow,one_mul]
  exact congrArg (j.variance / ·) len.symm

private theorem one_width {j : Job 2 2} (ok : Valid j) (cnt : j.cur.cut = 1)
    (i : Fin j.cur.cut) (value : j.variance /
      ((j.current.entries (i.castLE j.cut_le) (i.castLE j.cut_le):ℚ) /
        (j.current.before (i.castLE j.cut_le) * (j.current.denominator:ℚ)^2)) = 4398046511104) :
    j.widthWords = [4398046511104,1] := by
  have eq : j.widthSq = fun _ => 4398046511104 := by
    funext a
    have same : a = i := Fin.ext (by omega)
    rw [same,width_from_cache ok]
    exact value
  rw [Job.widthWords,eq,cnt]
  decide

theorem terminal_width (xs : Rows bottom.remaining) :
    (terminal xs).widthWords = [4398046511104,1] := by
  change (terminal []).widthWords = _
  let j := terminal []
  let i : Fin j.cur.cut := ⟨0,by decide⟩
  let r := i.castLE j.cut_le
  apply one_width (terminal_valid []) (by decide) i
  rw [show j.variance = 5192296858534827628530496329220096 by decide,
    show j.current.entries r r = 860651291502992840196096 by decide,
    show j.current.before r = 1 by decide,show j.current.denominator = 27 by decide]
  norm_num

theorem mixed_width : mixed.widthWords = [4398046511104,1] := by
  let i : Fin mixed.cur.cut := ⟨0,by decide⟩
  let r := i.castLE mixed.cut_le
  apply one_width mixed_valid (by decide) i
  rw [show mixed.variance = 4398046511104 by decide,
    show mixed.current.entries r r = 9 by decide,
    show mixed.current.before r = 1 by decide,show mixed.current.denominator = 3 by decide]
  norm_num

theorem single_weight : (terminal singleton).weightWords = [4096] ∧
    (terminal singleton).sums = [4096] := by
  let j := terminal singleton
  let i : Fin j.rows.length := ⟨0,by decide⟩
  have v : 0 < j.variance := ForestCost.variance_pos (terminal_valid singleton).ctx.positive 2 _
  have w : j.weight i = 2^(ScalarBounds.bits j.rows.length + Nat.pow 2 3 + 3) := by
    apply IntegerTable.lookup_min _ _ _ _ v
    obtain ⟨a,ha⟩ := (Suffix.minimum_spec
      (RationalReader.score (d:=0) (m:=j.cur.cols-0) (k:=j.cur.cut) j.basis j.point j.rows.get)
      (by decide)).2
    have eq : a = i := by
      apply Fin.ext
      have h : a.val < 1 := a.isLt
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    exact eq ▸ ha
  have one : (j.weight i:ℤ) = 4096 := by rw [w];decide
  have prefixMass : Weights.prefixMass j.weight i = 0 := by
    unfold Weights.prefixMass
    exact Finset.sum_eq_zero fun a _ => ite_eq_right (by change ¬ a.val < 0;omega)
  have last : (Weights.cumulative j.weight i:ℤ) = 4096 := by
    rw [Weights.cumulative,prefixMass,zero_add,one]
  change vw (fun a : Fin 1 => (j.weight a:ℤ)) = _ ∧
    vw (fun a : Fin 1 => (Weights.cumulative j.weight a:ℤ)) = _
  simp only [vw,List.ofFn_succ,List.ofFn_zero,List.cons.injEq,and_true]
  exact ⟨one,last⟩

#print axioms mixed_valid
#print axioms terminal_valid
#print axioms mixed_chart
#print axioms terminal_chart
#print axioms mixed_width
#print axioms terminal_width
#print axioms single_weight

end Boundary
end CVPRelease.AuxEntry
