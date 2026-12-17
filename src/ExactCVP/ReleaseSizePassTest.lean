import ExactCVP.ReleaseSizePassReduction

/-! # Physical boundary tests on arbitrary old memory -/

namespace CVPRelease.SizePass

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Backsolve (Table correction change)
open Edge (ExactRun Observed Log TableAt RowAt FitsTable loopLog)
open ScoreRAM (Traced)
open LinftySVP.Algorithm renaming Memory → Mem, bits → wordBits, State → MachineState,
  Program → Code, run → execute

namespace Test

noncomputable def header (s : Mem) (n a d : ℕ) : Mem :=
  ((s.update 230 n).update 231 a).update 232 d

theorem header_input {s : Mem} {a d n : ℕ} {C : Table n}
    (hi : 258 ≤ a) (data : TableAt s a C) : Input a d C (header s n a d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [header, Finsupp.update_apply]
  · simp [header, Finsupp.update_apply]
  · simp [header, Finsupp.update_apply]
  intro i j
  simp [header, Finsupp.update_apply, data i j, show a+i.val*n+j.val ≠ 230 by omega,
    show a+i.val*n+j.val ≠ 231 by omega, show a+i.val*n+j.val ≠ 232 by omega]

/-- At dimension zero the three bases may coincide. No payload is touched. -/
theorem empty_run (s : Mem) :
    Runs (window 258 0 0) passText (header s 0 258 258) 12 (writes 258 0) (fun y =>
      y 239 = 258 ∧ y 214 = 258 ∧ y 234 = 0 ∧ ∀ r, 256 < r → y r = s r) := by
  let C : Table 0 := fun i => Fin.elim0 i
  have data : TableAt s 258 C := fun i => Fin.elim0 i
  have h := header_input (d := 258) (by decide) data
  have fit : FitsTable 0 C := fun i => Fin.elim0 i
  apply (pass_contract (by decide) (by decide) h fit).1.result
  intro y _ done
  refine ⟨done.front, done.scratch, done.count, ?_⟩
  intro r hr
  rw [done.frame r (by rw [mem_writes, mem_low]; omega)]
  simp [header, Finsupp.update_apply, show r ≠ 230 by omega, show r ≠ 231 by omega,
    show r ≠ 232 by omega]

/-- A zero cache at width zero, with a gap before a dirty destination. -/
theorem singleton (s : Mem) :
    Runs (window 300 1 0) passText (header (s.update 258 0) 1 258 300) 54 (writes 300 1)
      (fun y => y 300 = 1 ∧ y 239 = 302 ∧ y 299 = s 299 ∧ y 302 = s 302 ∧ y 255 = s 255) := by
  let C : Table 1 := fun _ _ => 0
  have data : TableAt (s.update 258 0) 258 C := by
    intro i j
    fin_cases i
    fin_cases j
    simp [Finsupp.update_apply, C]
  have h := header_input (d := 300) (by decide) data
  have fit : FitsTable 0 C := fun _ _ => le_rfl
  apply (pass_contract (by decide) (by decide) h fit).1.result
  intro y _ done
  refine ⟨(done.values 0 0).trans (by decide), done.front, ?_, ?_, ?_⟩
  · rw [done.below 299 (by decide) (by decide)]
    simp [header, Finsupp.update_apply]
  · rw [done.tail 302 (by decide)]
    simp [header, Finsupp.update_apply]
  · rw [done.bank 255 (by decide) (by decide)]
    simp [header, Finsupp.update_apply]

def ties : Table 3 := ![![2,-3,0], ![0,2,3], ![0,0,2]]
def answer : Table 3 := ![![1,1,-3], ![0,1,-2], ![0,0,1]]

theorem fit : FitsTable 2 ties := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- At column 1, -3/2 rounds to -1. At column 2, 3/2 rounds to 2,
so the next dot is -6 and the last correction is 3. -/
theorem half_ties : Backsolve.change ties = Matrix.of answer := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

noncomputable def data (s : Mem) : Mem :=
  let u := ((s.update 258 2).update 259 (-3)).update 260 0
  let v := ((u.update 261 0).update 262 2).update 263 3
  ((v.update 264 0).update 265 0).update 266 2

noncomputable def entry (s : Mem) := header (data s) 3 258 267

theorem input (s : Mem) : Input 258 267 ties (entry s) := by
  apply header_input (by decide)
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [data, ties, Finsupp.update_apply]

/-- Tight layout. The output ends at 276, then the same three scratch
cells are used by all three backsolves. -/
theorem signed_run (s : Mem) :
    Runs (window 267 3 2) passText (entry s) 438 (writes 267 3) (fun y =>
      TableAt y 267 answer ∧ y 214 = 276 ∧ y 239 = 279 ∧
      y 259 = -3 ∧ y 240 = s 240 ∧ y 279 = s 279) := by
  apply (pass_contract (by decide) (by decide) (input s) fit).1.result
  intro y _ done
  have vals := done.values
  rw [half_ties] at vals
  refine ⟨vals, done.scratch, done.front, done.input.cache 0 1, ?_, ?_⟩
  · rw [done.bank 240 (by decide) (by decide)]
    simp [entry, data, header, Finsupp.update_apply]
  · rw [done.tail 279 (by decide)]
    simp [entry, data, header, Finsupp.update_apply]

theorem signed_order : outputs 267 3 (passLog 258 267 ties) =
    [(273,0),(270,0),(267,1),(274,0),(271,1),(268,1),(275,1),(272,-2),(269,-3)] := by
  rw [pass_order]
  decide

#print axioms empty_run
#print axioms singleton
#print axioms half_ties
#print axioms signed_run
#print axioms signed_order

/-- Here the return PC, 1091, determines the address width. The actual
window charges at most 11483 per tick for 438 ticks. -/
theorem placed (left right : Code) (len : left.length = 1000)
    (x : MachineState) (pc : x.pc = 1000) (live : x.halted = false)
    (s : Mem) (mem : x.mem = entry s) :
    ∃ z, execute (left ++ passProgram 1000 ++ right) 438 x = PMF.pure z ∧
      z.pc = 1091 ∧ z.halted = false ∧ z.time ≤ x.time + 5029554 ∧
      z.mem 239 = 279 ∧ TableAt z.mem 267 answer ∧
      ∀ k ≤ 438, ∀ u ∈ (execute (left ++ passProgram 1000 ++ right) k x).support,
        Kept 267 3 x.mem u.mem := by
  have code : At (left ++ passProgram 1000 ++ right) x.pc (passProgram x.pc) := by
    rw [pc, List.append_assoc]
    have place := (LinftySVP.Algorithm.Structured.At.self
      (left ++ (passProgram 1000 ++ right))).right.left
    rw [Nat.zero_add, len] at place
    exact place
  have h : Input 258 267 ties x.mem := mem.symm ▸ input s
  obtain ⟨z, paid⟩ := pass_paid (by decide) (by decide) h fit live code
  have time := paid.span.time
  rw [pc, show (window 267 3 2).unit (1000+91) * passTicks 3 = 5029554 by decide] at time
  have vals := paid.result.values
  rw [half_ties] at vals
  exact ⟨z, paid.run_eq, paid.next.trans (by rw [pc]), paid.live, time,
    paid.result.front, vals, paid.frames⟩

#print axioms placed

end Test

end CVPRelease.SizePass
