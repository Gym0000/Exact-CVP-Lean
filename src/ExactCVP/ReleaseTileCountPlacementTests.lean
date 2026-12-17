import ExactCVP.ReleaseTileCountPlaced
import ExactCVP.ReleaseTileCountTests

/-! # Two placed executions with stale registers and nonzero initial clocks -/

namespace CVPRelease.TileCount

open CVP.BlockSearch BudgetGate
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives

namespace Tests

/-- The first row count doubles as output. Thus an early accumulator store
would corrupt the first group. The stale accumulator exceeds the word budget. -/
theorem overlap :
    let m : Memory := Finsupp.single 200 10 + Finsupp.single 201 2 +
      Finsupp.single 202 100000 + Finsupp.single 203 9 + Finsupp.single 204 3 +
      Finsupp.single 205 7 + Finsupp.single 206 257 + Finsupp.single 207 257 +
      Finsupp.single 208 2 + Finsupp.single 257 5 + Finsupp.single 258 1 +
      Finsupp.single 259 3 + Finsupp.single 260 4 + Finsupp.single 26 (2^200) +
      Finsupp.single 256 (-9) + Finsupp.single 211 (-1)
    let s : State := ⟨1, m, false, 19, space m⟩
    let P : Program := [.halt] ++ fragment ctl (lowered program) 1 ++ [.halt]
    ∃ (k : ℕ) (z : State), k ≤ 190 ∧ run P k s = PMF.pure z ∧
      z.pc = 90 ∧ z.halted = false ∧ z.mem 210 = 1 ∧ z.mem 211 = 1 ∧
      z.mem 257 = 14 ∧ z.mem 258 = 1 ∧ z.mem 259 = 3 ∧ z.mem 260 = 4 ∧
      AccessBelow P s k 261 ∧ z.time ≤ 19 + bitCost 10 72 9 1 190 := by
  intro m s P
  let d := request 10 9 3 7
  let xs : Rows := [(5,1),(3,4)]
  let w := localWindow 10 (countBits 17) 261
  have i : d.AtInput m := by constructor <;> simp [d, request, m]
  have fit : d.Fits 17 := by constructor <;> decide
  have ok : d.pass = true := by decide
  have r : Room w d.n (allowance d.pass 17) := ⟨by decide, by rw [ok]; exact le_rfl⟩
  have src : Source w 17 257 xs := by
    apply Source.above _ (by decide) (by decide)
    constructor <;> simp [xs]
  have data : WordsAt m 257 (encodeRows xs) := by
    change WordsAt m 257 [5,1,3,4]
    simp only [wordsAt_cons, wordsAt_nil]
    simp [m]
  have stream : Stream w 17 m 257 257 xs :=
    ⟨src, by decide, by decide, by simp [m], by simp [m], by simp [m, xs], data⟩
  have put : At P s.pc (fragment ctl (lowered program) s.pc) := by
    have pos : At P 0 (([.halt] : Program) ++ fragment ctl (lowered program) 1) :=
      (At.self P).left
    exact pos.right
  obtain ⟨u, k, _, le, out, _, _, placed⟩ := program_correct r fit i (fun _ => stream)
  obtain ⟨z, mem, pc, running, path, _, _, _, seen, _, time⟩ := placed P s rfl rfl put
  subst u
  have same (a : ℕ) (ha : 257 < a) : z.mem a = m a :=
    out.data a (by omega) (fun _ => by omega)
  rw [ok] at le seen time
  have budget : programFuel true d.n xs.length = 190 := by decide
  have high : accessEnd true 257 257 xs.length = 261 := by decide
  rw [budget] at le time
  rw [high] at seen time
  rw [show addressBits 261 = 9 by decide, show addressBits s.pc = 1 by decide] at time
  refine ⟨k, z, le, path, pc, running, out.bit.trans (by decide), out.accepted.trans (by decide),
    (out.stored ok).word.trans (by decide),
    (same 258 (by decide)).trans ?_, (same 259 (by decide)).trans ?_,
    (same 260 (by decide)).trans ?_, seen, time⟩ <;> simp [m]

/-- The bank-only rejection has invalid stream fields, stale positive
decisions and a nonzero word just beyond the bank. -/
theorem dirty_rejection :
    let m : Memory := Finsupp.single 201 2 + Finsupp.single 202 100000 +
      Finsupp.single 205 513 + Finsupp.single 206 (-7) + Finsupp.single 207 (-11) +
      Finsupp.single 208 (-2) + Finsupp.single 26 (2^200) + Finsupp.single 210 1 +
      Finsupp.single 211 1 + Finsupp.single 256 (-1) + Finsupp.single 257 991
    let s : State := ⟨1, m, false, 37, space m⟩
    let P : Program := [.halt] ++ fragment ctl (lowered program) 1 ++ [.halt]
    ∃ (k : ℕ) (z : State), k ≤ 21 ∧ run P k s = PMF.pure z ∧
      z.pc = 90 ∧ z.halted = false ∧ z.mem 210 = 0 ∧ z.mem 211 = 0 ∧ z.mem 212 = -1 ∧
      z.mem 206 = -7 ∧ z.mem 207 = -11 ∧ z.mem 208 = -2 ∧ z.mem 257 = 991 ∧
      (∀ a, 256 < a → AtSteps P k s (fun mem op => a ∉ memoryAddresses mem op)) := by
  intro m s P
  let d := request 0 0 0 513
  have i : d.AtInput m := by constructor <;> simp [m, d, request]
  have fit : d.Fits 17 := by constructor <;> decide
  have r : Room (localWindow 0 17 257) d.n 17 := ⟨by decide, le_rfl⟩
  have put : At P s.pc (fragment ctl (lowered program) s.pc) := by
    have pos : At P 0 (([.halt] : Program) ++ fragment ctl (lowered program) 1) :=
      (At.self P).left
    exact pos.right
  obtain ⟨u, k, _, le, ⟨off, no, all⟩, fr, _, placed⟩ := reject_correct r fit i (by decide)
  obtain ⟨z, mem, pc, running, path, _, _, _, seen, _⟩ := placed P s rfl rfl put
  subst u
  refine ⟨k, z, le, path, pc, running, off, no, (all 0).balance.trans (by decide),
    (fr 206 (by rw [mem_writes]; omega)).trans ?_, (fr 207 (by rw [mem_writes]; omega)).trans ?_,
    (fr 208 (by rw [mem_writes]; omega)).trans ?_, (fr 257 (by rw [mem_writes]; omega)).trans ?_,
    fun _ high => seen.excludes high⟩ <;> simp [m]

#print axioms overlap
#print axioms dirty_rejection

end Tests
end CVPRelease.TileCount
