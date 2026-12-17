import ExactCVP.ReleaseMoveCountMoving

/-! # Boundary executions of the complete machine -/

namespace CVPRelease.MoveCount

open LinftySVP.Algorithm (Memory bits addressBits State Program run run_add)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis)
open CVP.Parameters (Schedule hot)
open Grid (entryBits)
open GridRAM (fields)
open scoped RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (instruction eval writeAddress)

open GridRAM (WriteBound dest charge tempBits operandBits)
open LinftySVP.Algorithm (space run_one)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Algorithm.LinkedBounds (PrefixBounds)
open Edge (ExactRun Observed Log)
open DenomRAM (addrLen addrLen_eq)

variable {P : Program} {x z v : State} {s u : Memory}
  {m n p j : ℕ} {A : Basis m n} {c : Schedule} {log : Log}

namespace Boundary

/-- No entry words, zero height, zero payload digits and one padded bin.
The multiplier is still two and the downstream count is positive. -/
theorem rank_zero (A : Basis m 0) (high : 257 < p) (input : Input A c p s) :
    Runs (window m 0 (2*m.size+4) c.q.size p) text s (7*m+100) writes
      (fun v => MoveOne (3*m+6) 0 1925185536 v ∧
        v 25 = 0 ∧ v 35 = 0 ∧ v 237 = ((2*m.size+4 : ℕ) : ℤ) ∧
        v 236 = 0 ∧ v 233 = 1 ∧ v 234 = 2 ∧ Input A c p v) := by
  obtain ⟨nil, g, _⟩ := GridRAM.Boundary.empty_fields (A := A) (p := p) (Nat.mul_zero m)
  have len : (Spec.svpBits A).length = 2*m.size+4 := by
    rw [input_length, total_eq, nil, Nat.size_zero, Nat.mul_zero]
    change 2*(m.size+0+0+(2+2*0)) = _
    omega
  have u : Moves.gridExponent A = 3*m+6 := by
    simp [Moves.gridExponent, g, Grid.storedBits, Grid.steps, Grid.matrixHeight, Grid.height,
      Grid.denomBits]
    omega
  have h : Moves.height A (Moves.gridExponent A) = 0 := by rw [height_exact, Nat.zero_mul]
  have d : hot c 0 = 0 := Nat.zero_div _
  have time : ticks m 0 (2*m.size+4) = 7*m+100 := by
    simp [ticks, scanTicks, arithmeticTicks, lengthTicks, hBound]
    omega
  have path := runs high input
  dsimp only at path
  rw [len, time] at path
  apply path.result
  intro v _ out
  have one := out.moveOne
  have counts := out.arithmetic.counts
  have width := out.arithmetic.heights.width
  have sum := out.sum
  have size := out.arithmetic.lengths.encoded
  dsimp only at one
  rw [h, d, u, show Moves.repetitions 0 0 4 = 1925185536 by decide +kernel] at one
  rw [h, d] at counts
  rw [g] at width
  rw [nil] at sum
  rw [len] at size
  exact ⟨one, width, sum, size, counts.digits, counts.bin, counts.multiplier, out.input⟩

/-- Zero rows and two columns. The nonempty dimension contributes two
payload bits while the zero divisor gives the total natural quotient. -/
theorem no_rows (A : Basis 0 2) (base : s 209 = 258) (divisor : s 214 = 0)
    (rows : s 258 = 0) (cols : s 259 = 2) :
    Runs (window 0 2 8 0 258) text s 21562 writes
      (fun v => MoveOne 152 324 556776195631349760 v ∧
        v 237 = 8 ∧ v 236 = 9 ∧ v 233 = 512 ∧ v 235 = 0 ∧ v 234 = 2) := by
  obtain ⟨nil, g, _⟩ := GridRAM.Boundary.empty_fields (A := A) (p := 258) rfl
  have input : Input A ⟨1,0⟩ 258 s := by
    refine ⟨base, divisor, GridRAM.basis_words.mpr ⟨rows, cols, ?_⟩⟩
    rw [nil]
    exact wordsAt_nil _ _
  have len : (Spec.svpBits A).length = 8 := by
    rw [input_length, total_eq, nil]
    decide +kernel
  have u : Moves.gridExponent A = 152 := by rw [Moves.gridExponent, g]; decide +kernel
  have h : Moves.height A (Moves.gridExponent A) = 324 := by rw [height_exact, u, len]
  have path := runs (by decide : 257 < 258) input
  dsimp only at path
  rw [len, show ticks 0 2 8 = 21562 by decide +kernel] at path
  apply path.result
  intro v _ out
  have one := out.moveOne
  have counts := out.arithmetic.counts
  have size := out.arithmetic.lengths.encoded
  dsimp only at one
  rw [h, u, show hot ⟨1,0⟩ 2 = 0 by decide +kernel,
    show Moves.repetitions 324 0 4 = 556776195631349760 by decide +kernel] at one
  rw [h, show hot ⟨1,0⟩ 2 = 0 by decide +kernel] at counts
  rw [len] at size
  exact ⟨one, size, counts.digits, counts.bin, counts.depth, counts.multiplier⟩

open GridRAM.Boundary (sample sample_values)

theorem sample_length : (Spec.svpBits sample).length = 30 := by
  rw [input_length, total_eq, sample_values.1]
  decide +kernel

theorem sample_u : Moves.gridExponent sample = 144 := by
  rw [Moves.gridExponent, sample_values.2.1]
  decide +kernel

theorem sample_h : Moves.height sample (Moves.gridExponent sample) = 176 := by
  rw [height_exact, sample_length, sample_u]

theorem sample_output (h : Result sample ⟨1,1⟩ 258 s) :
    MoveOne 144 176 236559543611375443529422694863835861061585192213081489408 s ∧
    s 25 = 3 ∧ s 35 = 6 ∧ s 238 = 9 ∧ s 237 = 30 ∧ s 236 = 8 ∧ s 233 = 256 ∧
    s 235 = 1 ∧ s 234 = 10889035741470030830827987437816582766592 := by
  have one := h.moveOne
  have counts := h.arithmetic.counts
  have width := h.arithmetic.heights.width
  have sum := h.sum
  have total := h.arithmetic.lengths.total
  have len := h.arithmetic.lengths.encoded
  dsimp only at one
  rw [sample_h, sample_u, show hot ⟨1,1⟩ 1 = 1 by decide +kernel,
    show Moves.repetitions 176 1 4 = 236559543611375443529422694863835861061585192213081489408
      by decide +kernel] at one
  rw [sample_h, show hot ⟨1,1⟩ 1 = 1 by decide +kernel] at counts
  rw [sample_values.2.1] at width
  rw [sample_values.1] at sum
  rw [total_eq, sample_values.1] at total
  rw [sample_length] at len
  exact ⟨one, width, sum, total, len, counts.digits, counts.bin, counts.depth, counts.multiplier⟩

/-- Arbitrary initial memory outside the two live registers and six
fields. In particular, the control cell and every temporary may be dirty. -/
noncomputable def fixture (s : Memory) :=
  (GridRAM.Boundary.residentFixture s).update 214 1

theorem sample_input (s : Memory) : Input sample ⟨1,1⟩ 258 (fixture s) := by
  have basis : Spec.basisFields sample = [2,1,-3,4,0,1] := by decide +kernel
  constructor
  · simp [fixture, GridRAM.Boundary.residentFixture, Finsupp.update_apply]
  · simp [fixture, Finsupp.update_apply]
  · simp [basis, fixture, GridRAM.Boundary.residentFixture, Finsupp.update_apply, wordsAt_cons]

/-- Nonzero PC with an arbitrary continuation, negative numerator, zero
numerator, and an exponent of 133 generated by the schedule. -/
theorem relocated (s : Memory) (time peak : ℕ) (rest : Program) :
    let P := List.replicate 1024 (.halt : LinftySVP.Algorithm.Instr) ++ (code 1024 ++ rest)
    let x : State := ⟨1024, fixture s, false, time, peak⟩
    ∃ t z, t ≤ 25715 ∧ run P t x = PMF.pure z ∧ z.pc = 1179 ∧ z.halted = false ∧
      MoveOne 144 176 236559543611375443529422694863835861061585192213081489408 z.mem ∧
      z.mem 25 = 3 ∧ z.mem 35 = 6 ∧ z.mem 238 = 9 ∧ z.mem 237 = 30 ∧
      z.mem 236 = 8 ∧ z.mem 233 = 256 ∧ z.mem 235 = 1 ∧
      z.mem 234 = 10889035741470030830827987437816582766592 ∧
      WordsAt z.mem 258 [2,1,-3,4,0,1] ∧ WriteBound P x t 36913 ∧
      z.time ≤ time + 8761993196225 ∧ z.peak ≤ max peak (space (fixture s) + 1107690) ∧
      (∀ a, 240 ≤ a → a ≤ 255 → z.mem a = s a) ∧
      ∀ fuel, run P (t+fuel) x = run P fuel z := by
  intro P x
  have here : At P 1024 (code 1024) := GridRAM.Boundary.padded 1024 _ rest
  obtain ⟨log,z,h⟩ := placed_run (x := x) (by decide : 257 < 258) (sample_input s) rfl here
  obtain ⟨one, g, sum, total, len, digits, bin, hotVal, f⟩ := sample_output h.cert.result
  have data := h.cert.result.input.data
  have bound := h.cert.duration
  have temps := h.temps
  have cost := h.time
  have basis : Spec.basisFields sample = [2,1,-3,4,0,1] := by decide +kernel
  rw [basis] at data
  rw [sample_length, show ticks 2 1 30 = 25715 by decide +kernel] at bound
  have width : (account sample ⟨1,1⟩ 258).width = 18445 := by
    change wordBudget 2 1 (Spec.svpBits sample).length (Nat.size 1) = _
    rw [sample_length]
    decide +kernel
  rw [width, show tempBits (dest 2 1 258) 18445 = 36913 by decide +kernel] at temps
  rw [width, sample_length, show ticks 2 1 30 = 25715 by decide +kernel] at cost
  change z.time ≤ time + charge 264 1179 18445 25715 at cost
  rw [show charge 264 1179 18445 25715 = 8761993196225 by decide +kernel] at cost
  refine ⟨log.length,z,bound,h.law,h.pc,h.live,one,g,sum,total,len,digits,bin,hotVal,f,
    data,temps,cost,?_,?_,h.resume⟩
  · exact peak_of_writes h.frame temps le_rfl h.member
  · intro a lo hi
    rw [preserve h.cert.path.frame a lo hi]
    change fixture s a = s a
    simp only [fixture, GridRAM.Boundary.residentFixture, Finsupp.update_apply]
    split_ifs <;> first | rfl | omega

#print axioms relocated
#print axioms rank_zero
#print axioms no_rows
#print axioms sample_output

end Boundary
end CVPRelease.MoveCount
