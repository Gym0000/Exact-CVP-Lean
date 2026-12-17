import ExactCVP.ReleaseCenterRAMCoordinate
import ExactCVP.ReleaseCenterRAMWords

/-!
# A reached center on the two-coordinate exhaustion tape

For the upper bidiagonal example in CenterBits the later draw was -u.
The caller gathers [0,-u,u] and the first row of shifted Gram data.
All-ones tags make the index invalid throughout the scalar scan.
-/

namespace CVPRelease.CenterRAM

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run step space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open RSA.Machine.Primitives
open CenterBits
open CVPBase.Distance (clear)

open CVP.BinaryFiber CVPBase RationalChart
open IntegerReverse (program before tapeBits)
open ScalarBounds (ratBits tapeBound attempts)

private theorem unit_widths (i : Fin 2) : testWidths i = 1 := by
  fin_cases i <;> decide

private theorem bidiagonal (i j : Fin (15*0+3)) :
    gsCoeff (levelMatrix testBasis testKey 0) i j =
      if i.val = j.val ∨ i.val + 1 = j.val then 1 else 0 := by
  let C := levelMatrix testBasis testKey 0
  have compute : gsCoeff C i j =
      Exact.div (Exact.dot (Exact.gs C i) (C.col j)) (Exact.lengthSq C i) := by
    rw [Exact.div_eq, Exact.dot_eq, Exact.gs_eq, Exact.lengthSq_eq]
    rfl
  rw [compute]
  fin_cases i <;> fin_cases j <;> decide

private theorem origin (i : Fin (15*0+3)) :
    gsCoordinate (levelMatrix testBasis testKey 0) i (fun _ => Exact.zero) = 0 := by
  simp only [Exact.zero_eq, gsCoordinate, dotProduct, mul_zero, Finset.sum_const_zero, zero_div]

private theorem example_fields :
    Fields (levelMatrix testBasis testKey 0) (by decide : 2 ≤ 15*0+3)
      (fun _ => Exact.zero) testWidths 1 := by
  constructor
  · intro i
    rw [origin, fits_iff]
    decide
  · intro i j _
    rw [bidiagonal, fits_iff]
    split <;> decide
  · intro i
    rw [unit_widths]
    exact zero_lt_one
  · intro i
    rw [unit_widths, fits_iff]
    decide

private theorem next_center (u : ℤ) :
    testCenter u 0 (before 0 ![u,-u]) = (u : ℚ) := by
  rw [testCenter, levelCenter_later, CVP.SmallRank.later, origin]
  simp [bidiagonal, Fin.sum_univ_succ, before, ChartBasis.concat]

variable {p src row vec : ℕ} {m : Memory} {W : Window}

private theorem example_data (u : ℤ)
    (len : m 248 = 3) (base : m 249 = (row : ℤ)) (ptr : m 250 = (vec : ℤ))
    (pairs : WordsAt m row [0,1,0,1,1,1,0,1]) (xs : WordsAt m vec [0,-u,u]) :
    LevelResident m row vec testBasis testKey 0 (by decide : 2 ≤ 15*0+3)
      (fun _ => Exact.zero) (fun _ => u) 0 (before 0 ![u,-u]) := by
  unfold LevelResident
  dsimp only
  rw [origin, resident_iff]
  refine ⟨len, base, ptr, ?_, ?_⟩
  · have coeff :
        laterRow (Fin.castLE (by decide : 2 ≤ 15*0+3) 0)
          (gsCoeff (levelMatrix testBasis testKey 0) (Fin.castLE (by decide : 2 ≤ 15*0+3) 0))
          = ![0,1,0] := by
      funext j
      rw [laterRow, bidiagonal]
      fin_cases j <;> decide
    rw [coeff]
    exact pairs
  · rw [coord_fields]
    simp only [wordsAt_cons, wordsAt_nil, and_true] at xs
    intro j
    fin_cases j <;> simp [before, ChartBasis.concat, xs.1, xs.2.1, xs.2.2]

/-- For every signed suffix, the actual first center is u/1 and the
attempt counter reaches its cap. All chunks remain tagged on return. -/
theorem exhausted_call (u : ℤ) (hp : 1 ≤ p)
    (loc : Layout W row vec 3) (len : m 248 = 3) (base : m 249 = (row : ℤ))
    (ptr : m 250 = (vec : ℤ)) (pairs : WordsAt m row [0,1,0,1,1,1,0,1])
    (xs : WordsAt m vec [0,-u,u]) (ctrl : Controls m 1 p src) (high : 257 < src)
    (tags : Pilot.B.Tagged m src (List.ofFn (fun _ : Fin (tapeBits 2 1 p) => true)))
    (room : src + tapeBits 2 1 p ≤ W.hi)
    (wide : ScalarLoop.width (u.natAbs.size + centerGrowth 3 1 p + p) ≤ W.width) :
    let B := u.natAbs.size + centerGrowth 3 1 p
    Runs W callText m (callTicks (levelTicks 3 1 u.natAbs.size p) B p) callWrites (fun out =>
      out 222 = u ∧ out 223 = 1 ∧ out 244 = u ∧ out 246 = (attempts p : ℤ) ∧
      Pilot.B.Tagged out src (List.ofFn (fun _ : Fin (tapeBits 2 1 p) => true))) := by
  let tape : Scalar.Tape (tapeBits 2 1 p) := fun _ => true
  have hz : program 1 p testWidths (testCenter u) tape = ![u,-u] := (CenterBits.exhausted u hp).1
  have h : Ready W m row vec src 1 p 1 u.natAbs.size testBasis testKey 0
      (by decide : 2 ≤ 15*0+3) (fun _ => Exact.zero) (Exact.integer 1) (fun _ => u) tape 0 := by
    refine ⟨example_fields, fun _ => le_rfl, hp, example_fields.reservation, loc, ?_, ?_,
      high, tags, room, wide⟩
    · change LevelResident m row vec testBasis testKey 0 (by decide : 2 ≤ 15*0+3)
        (fun _ => Exact.zero) (fun _ => u) 0 (before 0 (program 1 p testWidths (testCenter u) tape))
      rw [hz]
      exact example_data u len base ptr pairs xs
    · change Controls m (testWidths 0) p (chunkBase src 1 p (0 : Fin 2))
      simpa [unit_widths, chunkBase] using ctrl
  intro B
  apply (program_call h).result
  intro out _ res
  have co : Coordinate 1 p src B testWidths (testCenter u) tape 0 out := res.1
  have center := co.center
  have val := co.value
  have cnt := co.attempts
  rw [hz, next_center] at center cnt
  rw [hz] at val
  refine ⟨by rw [center.num, Rat.num_intCast], by rw [center.den, Rat.den_intCast]; rfl,
    val, ?_, co.tags⟩
  have ones := (IntegerReverse.integer_ones (example_fields.positive 0)
    (example_fields.reservation 0) hp u).2
  exact cnt.trans (congrArg (fun r : ℕ × ℤ => (r.1 : ℤ)) ones)

#print axioms exhausted_call

end CVPRelease.CenterRAM

