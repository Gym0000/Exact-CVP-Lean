import ExactCVP.ReleaseSpineRAMStable

/-! # Accounting for calls, reloads, and driver overhead -/

namespace CVPRelease.SpineRAM

open LinftySVP.Algorithm (Memory State Program Instr run bits addressBits space instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LevelReuse (Cache)
open PickScan (Fraction)
open WindowStep (Input inputBits)
open NextNorm (pack entryBits payloadBits Handoff FrameCall)
open Spine (Frame plan)

variable {n a d b j k l L F : ℕ} {s : ℚ} {p : Fraction} {u v w : Memory}
  {C : Cache n} {W : Window} {sq : Fin n → ℚ} {f g : Frame n} {fs : List (Frame n)}
  {entry z : State} {P : Program}

/-- Only the first call consumes the supplied, possibly signed fraction.
The following calls are charged at the canonical words physically reloaded. -/
def callsOnly (sq : Fin n → ℚ) (C : Cache n) (p : Fraction) : List (Frame n) → ℕ
  | [] => 0
  | f :: rest => callFuel sq C f p + total (rest.map fun g => callFuel sq C g (pack g.variance))

theorem callsOnly_cons (sq : Fin n → ℚ) (C : Cache n) (p : Fraction)
    (f g : Frame n) (fs : List (Frame n)) :
    callsOnly sq C p (f::g::fs) = callFuel sq C f p + callsOnly sq C (pack g.variance) (g::fs) := by
  simp [callsOnly, total_eq]

theorem accounting (hn : 0 < n) (tr : Spine.Trace sq n fs) (C : Cache n) (p : Fraction) :
    loopFuel sq C p fs + 1 = callsOnly sq C p fs + 29*fs.length := by
  induction tr generalizing p with
  | last ctx stop =>
    rw [loopFuel_single, roundFuel, bodyFuel, selectFuel, ite_eq_right hn.ne', armFuel, stop]
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, callsOnly, total_eq, List.map_nil,
      List.sum_nil, List.length_cons, List.length_nil]
    omega
  | @more f g fs ctx edge rest ih =>
    rw [loopFuel_cons, callsOnly_cons, roundFuel, bodyFuel, selectFuel, ite_eq_right hn.ne',
      armFuel, edge.variance, List.length_cons]
    simp only [Option.isSome_some, ite_true]
    have := ih (pack g.variance)
    omega

/-- One 29-instruction overhead on each proper call, 25 on the terminal
call, two initial instructions, and the three-instruction failed guard. -/
theorem Complete.instruction_count (h : Complete a d sq s C p u v) :
    let fs := plan sq s n
    fuel sq s C p = if n = 0 then 35 else
      NextNorm.fuel C 0 p (Pick.suffixData sq 0) s +
      (fs.tail.map fun g => NextNorm.fuel C g.start (pack g.variance) (g.data sq) g.variance).sum +
      29*fs.length + 1 := by
  intro fs
  split
  · rename_i zero
    subst n
    obtain ⟨eq, _, stop⟩ := Spine.plan_empty sq s 0
    rw [fuel, eq, loopFuel_single, roundFuel, bodyFuel, selectFuel, armFuel, stop]
    rfl
  · rename_i nz
    have counted := accounting (Nat.pos_of_ne_zero nz) h.chain C p
    have head : fs = Spine.call sq 0 s n :: fs.tail := by
      obtain ⟨_, eq⟩ := List.head?_eq_some_iff.mp (Spine.head_plan sq s n)
      unfold fs; rw [eq]; rfl
    have eq : callsOnly sq C p fs = NextNorm.fuel C 0 p (Pick.suffixData sq 0) s +
        (fs.tail.map fun g => NextNorm.fuel C g.start (pack g.variance)
          (g.data sq) g.variance).sum := by
      conv => lhs; rw [head, callsOnly, total_eq]
      rfl
    rw [← eq]
    change 2 + loopFuel sq C p fs = _
    change loopFuel sq C p fs + 1 = callsOnly sq C p fs + 29 * fs.length at counted
    omega

/-- Arrival times delimit adjacent paid intervals. -/
theorem arrival_succ (sq : Fin n → ℚ) (C : Cache n) (p : Fraction)
    (fs : List (Frame n)) (i : ℕ) (hi : i < fs.length) :
    arrival sq C p fs (i+1) = arrival sq C p fs i + roundFuel sq C fs[i] (actual p i fs[i]) := by
  rw [arrival, arrival, spent_next sq C p fs i hi, Nat.add_assoc]

theorem arrival_strict (sq : Fin n → ℚ) (C : Cache n) (p : Fraction)
    (fs : List (Frame n)) (i : ℕ) (hi : i < fs.length) :
    arrival sq C p fs i < arrival sq C p fs (i+1) := by
  rw [arrival_succ sq C p fs i hi, roundFuel]
  omega

theorem last_exit (sq : Fin n → ℚ) (s : ℚ) (C : Cache n) (p : Fraction) :
    let fs := plan sq s n
    arrival sq C p fs fs.length + 3 = fuel sq s C p := by
  intro fs
  rw [arrival, List.take_length, Nat.add_assoc]
  rfl

#print axioms callsOnly
#print axioms accounting
#print axioms Complete.instruction_count
#print axioms arrival_strict
#print axioms last_exit

end CVPRelease.SpineRAM
