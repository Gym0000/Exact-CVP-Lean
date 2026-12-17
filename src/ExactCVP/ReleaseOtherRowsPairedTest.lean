import ExactCVP.ReleaseOtherRowsCases

/-! # An end-to-end run with adjacent old and new buffers -/

namespace CVPRelease.OtherRows

open LinftySVP.Algorithm (Memory addressBits bits bits_add_bound bits_sub_bound State Program run)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (RowAt TableAt Fits FitsTable ExactRun)
open Split (IntTable)

namespace Test

open LabelMaterial.Test (pairs)

/-- Use the supplied four-occurrence test as the first fragment. Its
matrix, shift and two source vectors are shared with the second fragment. -/
def more : Bases := ⟨272,262,258,314,316,318⟩
def bothWin := LabelMaterial.window 322 2 2 3

theorem bothLayout : JointLayout bothWin LabelMaterial.Test.addresses more 2 4 2 2 2 := by
  refine ⟨LabelMaterial.consecutive_layout (by decide) (by decide),
    ⟨by decide, ⟨by decide,by decide⟩, ⟨by decide,by decide⟩, ⟨by decide,by decide⟩,
      ⟨by decide,by decide⟩, ⟨by decide,by decide⟩, ⟨by decide,by decide⟩,
      ?_,?_,?_,?_,?_⟩, ⟨?_,?_,?_,?_⟩, ?_, ?_⟩
  all_goals
    apply Finset.disjoint_left.mpr
    intro j h1 h2
    simp only [priorOutputs, payload, more, LabelMaterial.Test.addresses, LabelMaterial.consecutive,
      LabelMaterial.gathered, LabelMaterial.vectors, LabelMaterial.products, LabelMaterial.both,
      Finset.mem_union, mem_rg] at h1 h2
    omega

/-- Supply the extra five arguments and only the two signed words of the
second target. There is no initialization of the output or scratch. -/
noncomputable def extra (s : Memory) : Memory :=
  let d := (((s.update 215 316).update 217 258).update 218 314).update 219 318
  ((d.update 220 2).update 314 0).update 315 0

theorem bothData (s : Memory) :
    Entry more LabelMaterial.Test.original LabelMaterial.Test.rows LabelMaterial.Test.shift
      (LabelMaterial.Test.entry (extra s)) := by
  have old := LabelMaterial.Test.data (extra s)
  have args : Args more 2 2 2 (LabelMaterial.Test.entry (extra s)) := by
    refine ⟨old.original.num, old.input.args.cols, old.original.base, ?_, ?_, ?_, ?_, ?_,
      old.input.args.shift⟩ <;>
      norm_num [LabelMaterial.Test.entry, LabelMaterial.Test.payload, extra, more, Finsupp.update_apply]
  refine ⟨args, old.original.data, old.input.shift, old.input.rows, ?_⟩
  intro j
  rw [LabelMaterial.Test.high _ (by change 256 < 314+_; omega)]
  fin_cases j <;> norm_num [LabelMaterial.Test.original, LabelMaterial.Test.payload,
    extra, more, Finsupp.update_apply]

theorem bothValues :
    values LabelMaterial.Test.original LabelMaterial.Test.rows LabelMaterial.Test.shift =
      ![![16,-22],![8,14]] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [values, Twice.Cleared.V', Twice.Cleared.image_eq, LabelMaterial.Test.original,
      LabelMaterial.Test.rows, LabelMaterial.Test.shift, Fin.sum_univ_two]

/-- The old products end at 314, exactly where the second target begins.
The occurrence counts differ, and no descriptor needs repairing. -/
theorem paired (s : Memory) :
    Runs bothWin pipelineText (LabelMaterial.Test.entry (extra s)) 1371
      (pipelineWrites LabelMaterial.Test.addresses more 4 2 2 2) (fun z =>
        LabelMaterial.IdsAt z 264 pairs ∧ RowAt z 294 ![1,0,1,1] ∧
        TableAt z 298 ![![14,-8],![10,10],![14,-8],![14,-8]] ∧
        TableAt z 306 ![![4,-18],![0,0],![4,-18],![-4,18]] ∧
        TableAt z 258 LabelMaterial.Test.rows ∧ TableAt z 318 ![![16,-22],![8,14]]) := by
  have pa := LabelMaterial.Test.bounds
  have a : Bounds 3 LabelMaterial.Test.original LabelMaterial.Test.rows LabelMaterial.Test.shift :=
    ⟨pa.matrix, pa.shift, pa.rows, fun _ => Nat.zero_le _⟩
  obtain ⟨_, path, old, res⟩ := pipeline_exact bothLayout (LabelMaterial.Test.data (extra s))
    (bothData s) pa a le_rfl
  have keys := old.material.label
  have mid := old.mid
  have delta := old.delta
  have out := res.out
  rw [LabelMaterial.Test.key_values] at keys
  rw [LabelMaterial.Test.mid_values] at mid
  rw [LabelMaterial.Test.delta_values] at delta
  rw [bothValues] at out
  exact path.runs ⟨old.material.input.pairs, keys, mid, delta, res.input.rows, out⟩

#print axioms bothLayout
#print axioms paired

end Test
end CVPRelease.OtherRows
