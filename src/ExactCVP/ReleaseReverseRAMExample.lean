import ExactCVP.ReleaseReverseRAMBoundary

/-!
# A mixed overflow and first-hit example

Use the bidiagonal three-column chart with target (1/2,4,0) and old
suffix 1. The first row visited has center 3. Its index words all
overflow, so it stores 3. That changes the next center from 1/2 to
-5/2, where the very first proposal is accepted.
-/

namespace CVPRelease.ReverseRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open ScalarBounds (tapeBound ratBits)
open IntegerReverse (program before tapeBits)

open CVP.BinaryFiber CVPBase RationalChart
open IntegerReverse (timeoutAt timedOut)
open ScalarBounds (attempts)

def mixed : Problem 0 3 3 2 1 1 :=
  ⟨testBasis, testKey, 0, by decide,
    fun j => if j.val = 0 then ⟨1, 2, by decide, by decide⟩
      else if j.val = 1 then Exact.integer 4 else Exact.zero,
    Exact.integer 1, fun _ => 1, fun j => decide (0 < j.val)⟩

theorem mixed_rows :
    mixed.rows = [4,1, 0,1, 0,1, 1,1, 1,2, 0,1, 1,1, 0,1] ∧
      mixed.widths = [1,1, 1,1] ∧ vw mixed.y = [1] := by decide

theorem mixed_q (i : Fin 2) : mixed.q i = 1 := by fin_cases i <;> decide

private theorem projected (i : Fin 2) (v : Fin 3 → ℚ) :
    gsCoordinate mixed.matrix (i.castLE mixed.hk) v =
      Exact.div (Exact.dot (Exact.gs mixed.matrix (i.castLE mixed.hk)) v)
        (Exact.lengthSq mixed.matrix (i.castLE mixed.hk)) := by
  rw [Exact.div_eq, Exact.dot_eq, Exact.gs_eq, Exact.lengthSq_eq]
  rfl

theorem mixed_bounds : Bounds mixed 3 1 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun j => ?_, le_rfl, ?_⟩
  · intro i
    rw [projected, fits_iff]
    fin_cases i <;> decide
  · intro i j _
    rw [gsCoeff, projected, fits_iff]
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    rw [mixed_q]
    exact zero_lt_one
  · intro i
    rw [mixed_q, fits_iff]
    decide
  · change Nat.size 1 ≤ 1
    decide
  · intro i
    rw [mixed_q]
    decide

theorem mixed_centers :
    mixed.c 1 (before 1 ![-3,3]) = 3 ∧ mixed.c 0 (before 0 ![-3,3]) = -5/2 := by
  have neg : (-5/2 : ℚ) = ⟨-5, 2, by decide, by decide⟩ := by
    have h := Rat.num_div_den (⟨-5, 2, by decide, by decide⟩ : ℚ)
    change ((-5 : ℤ) : ℚ) / ((2 : ℕ) : ℚ) = _ at h
    push_cast at h
    exact h
  rw [neg]
  decide

theorem mixed_chunks :
    Scalar.chunk (w := tapeBound 1 1) mixed.tape (0 : Fin 2) = (fun j => decide (0 < j.val)) ∧
    Scalar.chunk (w := tapeBound 1 1) mixed.tape (1 : Fin 2) = (fun _ => true) := by
  have hb : 0 < tapeBound 1 1 := by decide
  constructor <;> funext j <;> simp [Scalar.chunk, mixed, Nat.add_pos_left hb]

/-- All 63-valued indices in the right-hand chunk are outside the
33-element proposal window. This ranges over the real attempt cap. -/
theorem mixed_overflow (j : Fin (attempts 1)) :
    let t := Scalar.chunk (w := tapeBound 1 1) mixed.tape (1 : Fin 2)
    ScalarBounds.count 1 3 1 = 33 ∧ (IntegerReverse.roll 1 1 3 t j).1.val = 63 := by
  rw [mixed_chunks.2]
  refine ⟨by decide, ?_⟩
  have eq := IntegerReverse.roll_words (q := 1) (w := 1) (p := 1) (by decide) (by decide)
    le_rfl 3 (fun _ => true) j
  have first := congrArg (fun u => u.1.val) eq
  exact first.trans (by decide)

theorem mixed_right :
    (∀ j, IntegerReverse.attemptAt 1 1 3 (fun _ : Fin (tapeBound 1 1) => true) j = none) ∧
      IntegerReverse.run 1 1 3 (fun _ : Fin (tapeBound 1 1) => true) = (attempts 1, 3) := by
  have h := IntegerReverse.integer_ones (q := 1) (w := 1) (p := 1) (by decide) (by decide) le_rfl 3
  push_cast at h
  exact h

private theorem value_of_run {q c : ℚ} {n b p : ℕ} {z : ℤ} {t : Scalar.Tape b}
    (h : IntegerReverse.run p q c t = (n,z)) : z = IntegerReverse.draw p q c t :=
  (congrArg Prod.snd h).symm

theorem mixed_out : mixed.out = ![-3,3] := by
  apply (IntegerReverse.program_eq_iff ..).mpr
  intro i
  fin_cases i
  · change (-3 : ℤ) = IntegerReverse.draw 1 (mixed.q 0) (mixed.c 0 (before 0 ![-3,3]))
      (Scalar.chunk (w := tapeBound 1 1) mixed.tape (0 : Fin 2))
    rw [mixed_q, mixed_centers.2, mixed_chunks.1]
    exact value_of_run IntegerReverse.first_accept.2.2
  · change (3 : ℤ) = IntegerReverse.draw 1 (mixed.q 1) (mixed.c 1 (before 1 ![-3,3]))
      (Scalar.chunk (w := tapeBound 1 1) mixed.tape (1 : Fin 2))
    rw [mixed_q, mixed_centers.1, mixed_chunks.2]
    exact value_of_run mixed_right.2

theorem mixed_status :
    timeoutAt 1 1 mixed.q mixed.c mixed.tape 1 = true ∧
    timeoutAt 1 1 mixed.q mixed.c mixed.tape 0 = false := by
  have out : program 1 1 mixed.q mixed.c mixed.tape = ![-3,3] := mixed_out
  unfold timeoutAt
  rw [out, mixed_centers.1, mixed_centers.2, mixed_chunks.1, mixed_chunks.2, mixed_q, mixed_q]
  refine ⟨(IntegerReverse.timedOut_iff (by decide : (0 : ℚ) < 1) _ _ _).mpr mixed_right.1,
    Bool.eq_false_iff.mpr ?_⟩
  intro fail
  have bad := (IntegerReverse.timedOut_iff (by decide : (0 : ℚ) < 1) _ _ _).mp fail
    ⟨0, ScalarBounds.attempts_pos _⟩
  rw [IntegerReverse.first_accept.2.1] at bad
  exact (by decide : some (-3 : ℤ) ≠ none) bad

#print axioms mixed
#print axioms mixed_rows
#print axioms mixed_overflow
#print axioms mixed_out
#print axioms mixed_status

end CVPRelease.ReverseRAM
