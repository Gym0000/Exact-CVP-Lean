import ExactCVP.ReleaseVerifyBlockCost
import ExactCVP.ReleaseVerifyBlockAdaptive

/-!
# Physical boundary tests

A prefix of two halt instructions puts the verifier at PC 2. The first
instruction after it destroys the output tag. Every initial scratch and
output word is supplied by an arbitrary integer function.
-/
namespace CVPRelease.VerifyBlock.Boundary

open CVP.Checks.AVW.Minimum
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open RSA.RAM.Lib

def program : Program := [.halt, .halt] ++ code 2 ++ [.const 250 (-1), .halt]

theorem here : At program 2 (code 2) :=
  placed_code [.halt, .halt] [.const 250 (-1), .halt]

theorem after : program[34]? = some (.const 250 (-1)) := by
  have len : ([.halt, .halt] ++ code 2 : Program).length = 34 := by
    rw [List.length_append, code_length]
    rfl
  rw [program, List.getElem?_append_right len.le, len]
  rfl

def zeroBlock : Block 1 := ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩

/-- The two off-diagonal CA entries differ. Only the correct orientation
gives a total of 12 at (1,0,0). -/
def skew : Block 2 :=
  ⟨fun _ _ => 1, fun _ _ => 2, fun i j => if i.val < j.val then 9 else 7⟩

def wordAt (dirty : ℕ → ℤ) (n : ℕ) (r : Option ℕ) (i : ℕ) : ℤ :=
  if i = 210 then n
  else if i = 212 then 257
  else if i = 246 then if r.isSome then 1 else 0
  else if i = 245 then (r.map Int.ofNat).getD (dirty i)
  else if i < 257 then dirty i
  else if n = 1 then 0
  else if i < 261 then 1
  else if i < 265 then 2
  else if i = 266 then 9 else 7

noncomputable section
variable (dirty : ℕ → ℤ) (n : ℕ) (r : Option ℕ)

def memory : Memory :=
  Finsupp.onFinset (Finset.range 269)
    (fun i => if i < 269 then wordAt dirty n r i else 0)
    (by
      intro i nz
      by_contra outside
      exact nz (ite_eq_right (mt Finset.mem_range.mpr outside)))

def caller : State := { init (memory dirty n r) with pc := 2 }

theorem cell (i : ℕ) : (caller dirty n r).mem i =
    if i < 269 then wordAt dirty n r i else 0 := rfl

theorem unrestricted (i : ℕ) (hi : i ∈ writes) : (caller dirty n r).mem i = dirty i := by
  rw [mem_writes] at hi
  rw [cell, ite_eq_left (by omega), wordAt, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

theorem supplied : Supply (caller dirty n r).mem r := by
  cases r <;> simp [Supply, cell, wordAt]

theorem one_input : Input (caller dirty 1 r).mem 257 zeroBlock r := by
  refine ⟨rfl, rfl, ?_, supplied ..⟩
  refine ⟨?_, ?_, ?_⟩ <;> intro i j <;>
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0] <;> rfl

theorem two_input : Input (caller dirty 2 r).mem 257 skew r := by
  refine ⟨rfl, rfl, ?_, supplied ..⟩
  refine ⟨?_, ?_, ?_⟩ <;> intro i j <;> fin_cases i <;> fin_cases j <;> rfl

/-- Actual pure return, followed by a destructive instruction on the very
next tick. The output is read at the certified live breakpoint. -/
def Demonstrates (s : State) (k : ℕ) {N : ℕ} (answer : Option (Coord N)) : Prop :=
  ∃ t : State, run program k s = PMF.pure t ∧ t.pc = 34 ∧ t.halted = false ∧
    BlockABI.Result t.mem answer ∧ observe N t.mem = answer ∧
    ∃ u : State, run program (k+1) s = PMF.pure u ∧ u.mem 250 = -1

theorem test {N : ℕ} (hN : 0 < N) {x : Block N}
    (input : Input (caller dirty N r).mem 257 x r) :
    Demonstrates (caller dirty N r) (ticks r) (verify hN x r) := by
  obtain ⟨t, ret⟩ := placed (input.standard hN (by decide)) (H := program) rfl here
  have pc : t.pc = 34 := ret.pc
  have fetch : program[t.pc]? = some (.const 250 (-1)) := by rw [pc]; exact after
  refine ⟨t, ret.run_eq, pc, ret.live, ret.result, ret.ordinary, constState t 250 (-1), ?_, ?_⟩
  · rw [run_add, ret.run_eq, PMF.pure_bind, run_one, step_const _ _ _ _ ret.live fetch]
  · change (t.mem.update 250 (-1)) 250 = -1
    simp

/-- A stale positive tag and stale coordinates may be present. Zero is a
valid candidate, and the singleton decoder also handles an oversized one. -/
theorem singleton_cases :
    Demonstrates (caller dirty 1 (some 0)) 29 (N := 1) (some (0,0,0)) ∧
    Demonstrates (caller dirty 1 (some 1000000)) 29 (N := 1) none := by
  exact ⟨test dirty _ (by decide) (one_input dirty (some 0)),
    test dirty _ (by decide) (one_input dirty (some 1000000))⟩

/-- All three inputs decode to the same point. They exercise a smaller,
equal and larger candidate than its true sum. A fourth run aborts with
the candidate register still arbitrary. -/
theorem skew_cases :
    Demonstrates (caller dirty 2 (some 4)) 29 (N := 2) none ∧
    Demonstrates (caller dirty 2 (some 12)) 29 (N := 2) (some (1,0,0)) ∧
    Demonstrates (caller dirty 2 (some 20)) 29 (N := 2) none ∧
    Demonstrates (caller dirty 2 none) 4 (N := 2) none :=
  ⟨test dirty _ (by decide) (two_input dirty (some 4)),
    test dirty _ (by decide) (two_input dirty (some 12)),
    test dirty _ (by decide) (two_input dirty (some 20)),
    test dirty _ (by decide) (two_input dirty none)⟩

/-- The last address is the exclusive end minus one. Reversing the two
indices of CA in this example would fetch 7 instead of 9. -/
theorem ca_order :
    event (N := 2) (by decide) 257 skew (some 12) 20 = some (.read 266 9) ∧
    (caller dirty 2 (some 12)).mem 267 = 7 ∧
    caAddr 257 (N := 2) (1,1,1) = 268 := ⟨rfl, rfl, rfl⟩

end

#print axioms program
#print axioms wordAt
#print axioms unrestricted
#print axioms singleton_cases
#print axioms skew_cases
#print axioms ca_order

end CVPRelease.VerifyBlock.Boundary
