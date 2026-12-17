import ExactCVP.ReleaseWindowStepRuns

/-! # Host observations of each indirect load added by the wrapper -/

namespace CVPRelease.WindowStep

open LinftySVP.Algorithm (Memory bits addressBits State Instr Program run instructionCost)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
open LinftySVP.Algorithm.Structured.Op (writeAddress instruction eval)
open LinftySVP.Random (bits_mul_le)
open CVPBase
open GramCore (Data Column)
open GramRebase (cache)
open CacheRAM (Materialized diagonals predecessors denominator)
open Spec (Basis)
open LevelReuse (Cache)
open PickScan (Fraction Represents Arrays pivots power fourth scaled)
open ExpLoop (Exact)

variable {m n h a i H : ℕ} {D : ℤ} {X : Data m n} {y : Column m}
  {A : Basis m n} {t : Fin m → ℚ} {s : ℚ} {p : Fraction} {u v : Memory}
  {C : Cache n} {W : Window}

open Edge (Observed ExactRun Log)
open Chunks (blockLog indirect Follows)
open LinftySVP.Algorithm (constState run_one step_const)

variable {xs : Fin (n-h) → ℚ}

/-- The thirteenth instruction reads D from the end of the materialization. -/
def setupLog (a n : ℕ) (D : ℤ) : Log :=
  List.replicate 12 none ++ [some (.read (denominator a n) D), none, none]

theorem setup_accesses (l : Room W a h C p H) (high : 257 ≤ a) (hh : h ≤ n)
    (x : Input a h C p u) : Observed setup u (setupLog a n C.denominator) := by
  obtain ⟨v, path, ptr, f, pre⟩ := pointer_exact l x
  have y := x.frame high (f.mono (setup_sub.trans search_sub))
  obtain ⟨z, step, hdr, g, wr⟩ := suffix_exact l hh y ptr
  have mem := (y.frame high (g.mono (setup_sub.trans search_sub))).resident.den
  have big : 256 < denominator a n := by unfold denominator predecessors diagonals CacheRAM.targets; omega
  have first : Observed (block pointerOps) u (List.replicate 5 none) :=
    Observed.ops _ (by simp [pointerOps, Named.Op.lower]) rfl
  have second : Observed (block suffixOps) v (List.replicate 5 none) :=
    Observed.ops _ (by simp [suffixOps, Named.Op.lower]) rfl
  have third : Observed (block scaleOps) z
      [none, none, some (.read (denominator a n) C.denominator), none, none] := by
    apply Observed.ops _ (by simp [scaleOps, Named.Op.lower])
    simp [scaleOps, blockLog, Named.Op.lower, instruction, eval, indirect,
      Finsupp.update_apply, hdr.ptr, show denominator a n ≠ 209 by omega,
      show denominator a n ≠ 216 by omega, mem]
  exact first.seq ⟨path,f,pre⟩ rfl (second.seq ⟨step,g,wr⟩ rfl third)

def readLog (a : ℕ) (C : Cache n) (j : Fin n) : Log :=
  [none, none, none, some (.read (diagonals a n + j.val) (C.entries j j)), none,
   some (.read (predecessors a n + j.val) (C.before j)), none, none, none]

def advanceLog (a : ℕ) (C : Cache n) (j : Fin n) : Log :=
  List.replicate 3 none ++ (readLog a C j ++ (List.replicate 7 none ++ List.replicate 3 none))

/-- An entry for every handoff tick. In particular the exhausted case has
five explicit no-access observations. -/
def tailLog (a h : ℕ) (C : Cache n) (xs : Fin (n-h) → ℚ) (s : ℚ) : Log :=
  if ht : cut xs s n < n-h then
    [none, none] ++ advanceLog a C (Pick.offset h ⟨cut xs s n, ht⟩)
  else List.replicate 5 none

theorem tail_length (a h : ℕ) (C : Cache n) (xs : Fin (n-h) → ℚ) (s : ℚ) :
    (tailLog a h C xs s).length = tailSteps xs s n := by
  unfold tailLog tailSteps
  split <;> rfl

theorem fetch_accesses (high : 257 ≤ a) (x : Input a h C p u) (j : Fin (n-h))
    (loc : Located a n h j.val u) :
    Observed (block fetchOps) u (readLog a C (Pick.offset h j)) := by
  have di := loc.diag
  have pr := loc.prev
  rw [(addresses a n h j).1] at di
  rw [(addresses a n h j).2] at pr
  have large : 256 < diagonals a n := by unfold diagonals CacheRAM.targets; omega
  have large' : 256 < predecessors a n := by unfold predecessors; omega
  apply Observed.ops _ (by simp [fetchOps, Named.Op.lower])
  simp only [ite_true, ite_eq_right (show (59 : ℕ) ≠ 63 by decide),
    ite_eq_right (show (60 : ℕ) ≠ 63 by decide), ite_eq_right (show (60 : ℕ) ≠ 61 by decide),
    Int.toNat_natCast, bank_address_zero, fetchOps, readLog, blockLog, Named.Op.lower,
    instruction, eval, indirect,
    Finsupp.update_apply, di, pr, ite_eq_right (show diagonals a n + (Pick.offset h j).val ≠ 63 by omega),
    ite_eq_right (show predecessors a n + (Pick.offset h j).val ≠ 63 by omega),
    ite_eq_right (show predecessors a n + (Pick.offset h j).val ≠ 61 by omega),
    x.resident.diag, x.resident.prev]

theorem max_accesses (u : Memory) : Observed chooseMax u (List.replicate 3 none) := by
  intro P z mem live here
  obtain ⟨test, _, jump, arm⟩ := Returning.if_parts here
  rw [bank_address_zero] at test
  let v := testState 66 (z.pc+3) z
  have first : Follows P z [none] := Follows.jump test
  refine first.append (u := v) (r := [none,none]) (test_run live test) ?_
  by_cases on : 0 < u 66
  · have pc : v.pc = z.pc+3 := by simp [v, LinftySVP.Algorithm.Structured.testState_pc, mem, on]
    have yes : Observed (block raiseOps) u [none,none] :=
      Observed.ops _ (by simp [raiseOps, Named.Op.lower]) rfl
    apply yes P v mem rfl
    rw [pc]
    exact arm
  · have pc : v.pc = z.pc+1 := by simp [v, LinftySVP.Algorithm.Structured.testState_pc, mem, on]
    apply Follows.transfer (target := z.pc+3+2) rfl
    rw [pc]
    exact jump

theorem advance_accesses (l : Room W a h C p H) (high : 257 ≤ a)
    (out : Chosen a h C p xs s u) (ht : cut xs s n < n-h) :
    Observed advance u (advanceLog a C (Pick.offset h ⟨cut xs s n, ht⟩)) := by
  let j : Fin (n-h) := ⟨cut xs s n, ht⟩
  obtain ⟨v, step, loc, f, pre⟩ := locate_exact l out
  have y := out.frame high f
  obtain ⟨z, path, read, g, wr⟩ := fetch_exact l high y j loc
  obtain ⟨r, mul, _, fr, pr⟩ := cross_exact l (y.frame high g) j read
  have first : Observed (block locateOps) u (List.replicate 3 none) :=
    Observed.ops _ (by simp [locateOps, Named.Op.lower]) rfl
  have second := fetch_accesses high y.input j loc
  have third : Observed (block crossOps) z (List.replicate 7 none) :=
    Observed.ops _ (by simp [crossOps, Named.Op.lower]) rfl
  exact first.seq ⟨step,f,pre⟩ rfl (second.seq ⟨path,g,wr⟩ rfl
    (third.seq ⟨mul,fr,pr⟩ rfl (max_accesses r)))

theorem stop_accesses (off : ¬0 < u 58) : Observed finish u [none,none,none,none] := by
  intro P z mem live here
  obtain ⟨test, arm, jump, _⟩ := Returning.if_parts here
  rw [bank_address_zero] at test
  let v := testState 58 (z.pc+4) z
  have first : Follows P z [none] := Follows.jump test
  have pc : v.pc = z.pc+1 := by simp [v, LinftySVP.Algorithm.Structured.testState_pc, mem, off]
  refine first.append (u := v) (r := [none,none,none]) (test_run live test) ?_
  have fetch : P[v.pc]? = some (.const 55 1) := by
    rw [pc]
    exact arm 0 (Nat.zero_lt_one)
  have second : Follows P v [none] := Follows.single (by rw [fetch]; rfl)
  have path : run P 1 v = PMF.pure (constState v 55 1) := by
    rw [run_one, step_const P v 55 1 rfl fetch]
  refine second.append (r := [none,none]) path ?_
  apply Follows.transfer (target := z.pc+4+(lowered advance).size) rfl
  change At P (v.pc+1) _
  rw [pc]
  exact jump

theorem tail_accesses (l : Room W a h C p H) (high : 257 ≤ a)
    (out : Chosen a h C p xs s u) : Observed handoff u (tailLog a h C xs s) := by
  obtain ⟨sub, test, _⟩ := subtract l out
  let v := u.update 58 (u 204 - u 51)
  have first : Observed (.atom (.sub r[58] r[204] r[51])) u [none] := by
    intro P z _ _ here
    have fetch : P[z.pc]? = some (.sub 58 204 51) := by exact here 0 (Nat.zero_lt_one)
    exact Follows.single (by rw [fetch]; rfl)
  have path : ExactRun W (.atom (.sub r[58] r[204] r[51])) u v 1 handoffWrites :=
    ⟨sub.steps, sub.frame, sub.writes⟩
  unfold tailLog
  split
  · rename_i ht
    let j := Pick.offset (m := n) h ⟨cut xs s n, ht⟩
    refine first.seq (r := [none] ++ advanceLog a C j) path rfl ?_
    intro P z mem live here
    obtain ⟨guard, _, _, arm⟩ := Returning.if_parts here
    rw [bank_address_zero] at guard
    let b := testState 58 (z.pc+4) z
    have on : 0 < v 58 := test.mpr ht
    have pc : b.pc = z.pc+4 := by simp [b, LinftySVP.Algorithm.Structured.testState_pc, mem, on]
    refine (Follows.jump guard).append (u := b) (test_run live guard) ?_
    apply advance_accesses l high (out.frame high sub.frame) ht P b mem rfl
    rw [pc]
    exact arm
  · rename_i ht
    exact first.seq path rfl (stop_accesses (mt test.mp ht))

#print axioms setup_accesses
#print axioms stop_accesses
#print axioms tail_accesses

end CVPRelease.WindowStep
