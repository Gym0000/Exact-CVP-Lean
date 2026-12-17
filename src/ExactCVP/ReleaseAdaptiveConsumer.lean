import ExactCVP.ReleaseAdaptiveRun

/-!
# A one-call client with different return times

After the placed vote the true branch skips a constant write. The false
branch executes it and represents an abort. The leaf copies the bit to
215, using the exhausted countdown as zero. One more instruction would
destroy this output. All PCs are absolute and the placement is arbitrary.
-/

namespace CVPRelease.Adaptive.Consumer

open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose Guest CVPRelease.Flow

def saveOps : Ops := [.add ⟨215, by decide⟩ ⟨229, by decide⟩ ⟨217, by decide⟩]
def saveText : Text := block saveOps
def save : Program := [.add 215 229 217]

def tail (pc : ℕ) : Program :=
  [.jmpPos 229 (pc+2), .const 229 0, .add 215 229 217, .const 215 (-1)]

def code (pc : ℕ) (Z : Program) : Program := Repeat.code pc Z ++ tail (Repeat.endPC pc Z.length)

theorem placed_code (before Z after : Program) :
    Placed (before ++ code before.length Z ++ after) before.length (code before.length Z) := by
  intro j hj
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem save_fragment (pc : ℕ) : fragment ctl (lowered saveText) pc = save := rfl

variable {H Z : Program} {pc : ℕ} {s : State} {b : Bool} {m : Memory}

theorem tail_placed (pl : Placed H pc (code pc Z)) :
    Placed H (Repeat.endPC pc Z.length) (tail (Repeat.endPC pc Z.length)) := by
  have loc := Compile.placed_right (c := Repeat.code pc Z) (d := tail (Repeat.endPC pc Z.length)) pl
  rw [← Repeat.nextPC] at loc
  exact loc

/-- The actual one-instruction text has a PrefixIn and Runs certificate,
with its exact operand-dependent bill. It never reads the old output. -/
theorem save_runs (bit : m 229 = Verdict.word b) (zero : m 217 = 0) :
    Repeat.Certified saveOps m {215} (25 + b.toNat) (fun u => u 215 = Verdict.word b) := by
  apply Repeat.certify
  · intro op hop d
    obtain rfl := List.mem_singleton.mp hop
    intro h
    cases h
  · simp [saveOps, writesIn, Named.Op.lower, Op.writeAddress]
  · simp [saveOps, evalBlock, Named.Op.lower, Op.eval, bit, zero]
  · change 25 + bits (m 229) + bits (m 217) + 0 = _
    rw [bit, zero]
    cases b <;> rfl

/-- An abort has a two-tick dispatch, a positive reply a one-tick dispatch. -/
def dispatchTicks (b : Bool) := if b then 1 else 2
def dispatchTime (pc : ℕ) (b : Bool) :=
  9 + addressBits (pc+2) + b.toNat + if b then 0 else 9

def dispatchCap (pc : ℕ) : Charge := ⟨2, 9 + addressBits (pc+2) + 9⟩

theorem dispatch (pl : Placed H pc (tail pc)) (pos : s.pc = pc) (live : s.halted = false)
    (bit : s.mem 229 = Verdict.word b) (zero : s.mem 217 = 0) :
    ∃ t, Move H {215,229} (dispatchCap pc) s t ⟨dispatchTicks b, dispatchTime pc b⟩ ∧
      t.pc = pc+2 ∧ t.mem 229 = Verdict.word b ∧ t.mem 217 = 0 := by
  have fetch : H[s.pc]? = some (.jmpPos 229 (pc+2)) := by
    rw [pos]
    exact pl 0 (by simp [tail])
  let u := testState 229 (pc+2) s
  have jump : Clear.Path H s u 1 (9 + addressBits (pc+2) + b.toNat) {215,229} := by
    have j := Clear.Path.jump (E := {215,229}) live fetch (bit.trans (Repeat.word_nat b))
    rw [show addressBits b.toNat = b.toNat by cases b <;> rfl] at j
    exact j
  cases b with
  | true =>
    have dest : u.pc = pc+2 := by simp [u, testState_pc, bit, Verdict.word]
    exact ⟨u, ⟨jump, (by decide : 1 ≤ 2), Nat.add_le_add_left (by decide : 1 ≤ 9) _⟩, dest, bit, zero⟩
  | false =>
    have pos' : u.pc = pc+1 := by simp [u, testState_pc, bit, Verdict.word, pos]
    have placed : Placed H u.pc Repeat.reject := by
      rw [pos']
      intro i hi
      obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      exact pl 1 (by simp [tail])
    obtain ⟨t, path, next, value, same⟩ := (Repeat.reject_runs u.mem).exec
      (H := H) (s := u) jump.live placed
    refine ⟨t, ⟨jump.join (path.enlarge (by simp)), le_rfl, le_rfl⟩, ?_, value, ?_⟩
    · rw [next, pos']
      rfl
    · exact (same 217 (by simp)).trans zero

theorem save_return (pl : Placed H pc (tail pc)) (pos : s.pc = pc+2)
    (live : s.halted = false) (bit : s.mem 229 = Verdict.word b) (zero : s.mem 217 = 0) :
    ∃ t, Move H {215,229} ⟨1,26⟩ s t ⟨1,25+b.toNat⟩ ∧
      t.pc = pc+3 ∧ t.mem 215 = Verdict.word b := by
  have placed : Placed H s.pc save := by
    rw [pos]
    intro i hi
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact pl 2 (by simp [tail])
  obtain ⟨t, path, next, value, _⟩ := (save_runs bit zero).exec (H := H) live placed
  refine ⟨t, ⟨path.enlarge (by simp), le_rfl, ?_⟩, ?_, value⟩
  · cases b <;> decide
  · rw [next, pos]
    rfl

/-- The adversarial suffix really does overwrite the answer on the next tick. -/
theorem clobber (pl : Placed H pc (tail pc)) (pos : s.pc = pc+3)
    (live : s.halted = false) :
    H[s.pc]? = some (.const 215 (-1)) ∧
    ∃ t : State, run H 1 s = PMF.pure t ∧ t.mem 215 = -1 := by
  have fetch : H[s.pc]? = some (.const 215 (-1)) := by
    rw [pos]
    exact pl 3 (by simp [tail])
  refine ⟨fetch, constState s 215 (-1), ?_, ?_⟩
  · rw [run_one, step_const H s 215 (-1) live fetch]
  · change (s.mem.update 215 (-1)) 215 = -1
    simp

#print axioms saveOps
#print axioms saveText
#print axioms save
#print axioms tail
#print axioms code
#print axioms save_runs
#print axioms dispatch
#print axioms save_return
#print axioms clobber

end CVPRelease.Adaptive.Consumer
