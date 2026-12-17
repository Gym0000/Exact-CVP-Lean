import ExactCVP.ReleaseHashBlockBoundary

/-! # Concrete dirty-memory handoff and an unrestricted signed test -/

namespace CVPRelease.HashBlock

open CVP.Checks.AVW.HighBits CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open CVPRelease.Edge (ExactRun)
open CVPBase.Encoding

namespace Boundary

/-- A test fixture over arbitrary old memory. Initialize only the actual
request, the wire pointer and three input words. -/
noncomputable def fixture (m : Memory) : Memory :=
  let a := ((m.update 258 3).update 259 7).update 260 9
  let b := ((a.update 204 274).update 210 1).update 211 2
  let c := ((b.update 212 258).update 213 261).update 214 3
  let d := ((c.update 215 5).update 242 2).update 243 3
  d.update 244 1024

theorem fixture_input (m : Memory) :
    BlockABI.Encoded (fixture m) 258 singleton ∧
    BlockABI.Request (fixture m) 1 2 258 261 3 5 1 3 1024 ∧ (fixture m) 204 = 274 := by
  refine ⟨singleton_encoded ?_ ?_ ?_, ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩, ?_⟩ <;>
    simp [fixture, Finsupp.update_apply]

theorem fixture_keeps (m : Memory) :
    (fixture m) 30 = m 30 ∧ (fixture m) 256 = m 256 ∧
    ∀ i : ℕ, 261 ≤ i → (fixture m) i = m i := by
  refine ⟨by simp [fixture, Finsupp.update_apply], by simp [fixture, Finsupp.update_apply], ?_⟩
  intro i hi
  simp [fixture, Finsupp.update_apply, show i ≠ 244 by omega, show i ≠ 243 by omega,
    show i ≠ 242 by omega, show i ≠ 215 by omega, show i ≠ 214 by omega, show i ≠ 213 by omega,
    show i ≠ 212 by omega, show i ≠ 211 by omega, show i ≠ 210 by omega, show i ≠ 204 by omega,
    show i ≠ 260 by omega, show i ≠ 259 by omega, show i ≠ 258 by omega]

def expected : List ℤ := [2, -4,-4,-4,-4, 5,5,5,5, 6,6,6,6]

/-- An actual ZWT continuation on a canonical test. The encoder reservation
begins immediately after the raw integer interval and ends at the window
limit. No setup instruction is needed at the handoff. -/
theorem dirty_handoff (m : Memory) :
    let W : Window := ⟨258,873,122,by decide⟩
    Runs W program (fixture m) 207 (writes 261 2) (fun u =>
      WordsAt u 261 expected ∧ u 202 = 261 ∧ u 203 = 13 ∧ u 204 = 274 ∧
      (∀ i : ℕ, 274 ≤ i → u i = m i) ∧
      Runs W OutStream.stream u 4639 (OutStream.writes 274 (1+(encode expected).length))
        (OutStream.Complete u 261 274 13 (encode expected))) := by
  intro W
  obtain ⟨enc, req, wire⟩ := fixture_input m
  have lay : Layout W 1 2 258 261 :=
    ⟨by decide, by decide, by decide, by decide, apart_disjoint (.inl le_rfl)⟩
  have ol : OutStream.Layout W false 261 274 (OutStream.zwtCount 2) (OutStream.zwtWidth 2) :=
    OutStream.Layout.of_apart (by decide) (by decide) (by decide) (by decide) (.inl le_rfl)
  apply (program_stream_runs (by decide) (by decide) (by decide) (by decide) enc req
    lay singleton_widths le_rfl).result
  rintro u fr ⟨f, keep, _, next⟩
  have dest := keep.trans wire
  have onward := next (by decide) 274 dest ol
  let q := input (by decide) singleton 2 3 5 1 3 1024
  have data : WordsAt u 261 (fields q) := f.data
  have word : Spec.zwtBits q.1 q.2.1 q.2.2 = encode expected := congrArg CVPBase.Encoding.encode singleton_fields
  have val : fields q = expected := singleton_fields
  rw [val] at data
  change Runs W OutStream.stream u 4639 (OutStream.writes 274 (1+(Spec.zwtBits q.1 q.2.1 q.2.2).length))
    (OutStream.Complete u 261 274 13 (Spec.zwtBits q.1 q.2.1 q.2.2)) at onward
  rw [word] at onward
  refine ⟨data, f.base, f.count, dest, ?_, onward⟩
  intro i hi
  exact (fr i (by rw [mem_writes, mem_scratch]; omega)).trans ((fixture_keeps m).2.2 i (by omega))

/-- Equal sides, a shift divisor larger than every entry and multiplier zero.
Here |rhs| exceeds P¹¹, so the general signed-test interface matters. -/
theorem zero_multiplier {m : Memory} (enc : BlockABI.Encoded m 258 asymmetric)
    (req : BlockABI.Request m 2 2 258 270 1 0 4 0 (-9999)) :
    Runs (window 2 2 258 270 14) program m 207 (writes 270 2) (fun u =>
      WordsAt u 270 [2,9999,9999,9999,9999,0,0,0,0,0,0,0,0] ∧
      u 202 = 270 ∧ u 203 = 13 ∧ u 204 = m 204) := by
  have lay : Layout (window 2 2 258 270 14) 2 2 258 270 :=
    layout_window (by decide) (by decide) (apart_disjoint (.inl le_rfl))
  have h : Widths asymmetric 2 1 0 4 0 (-9999) 14 := by
    apply Widths.of_lt (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    intro i j
    simp only [asymmetric]
    omega
  have list : fields (input (by decide) asymmetric 2 1 0 4 0 (-9999)) =
      [2,9999,9999,9999,9999,0,0,0,0,0,0,0,0] := by decide
  apply (program_runs (by decide) (by decide) (by decide) (by decide) enc req lay h le_rfl).result
  intro u fr done
  rw [← list]
  exact ⟨done.fields.data, done.fields.base, done.fields.count, (preserved fr lay.dstLow).1⟩

end Boundary
end CVPRelease.HashBlock

#print axioms CVPRelease.HashBlock.Boundary.fixture_input
#print axioms CVPRelease.HashBlock.Boundary.dirty_handoff
#print axioms CVPRelease.HashBlock.Boundary.zero_multiplier
