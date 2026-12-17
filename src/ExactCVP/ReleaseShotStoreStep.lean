import ExactCVP.ReleaseShotStoreCode

/-! # Exact paths for the guarded read and the common store -/

namespace CVPRelease.ShotStore

open LinftySVP.Algorithm (Memory bits addressBits)
open LinftySVP.Algorithm.Structured (At fragment testState testState_pc)
open LinftySVP.Algorithm.Structured.Named.Op (lower)
open LinftySVP.Algorithm.Structured.Op (eval instruction writeAddress)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open SVPBoost (Reply)
open Edge (ExactRun Observed)
open ScoreRAM (Traced)
open Chunks (Follows indirect blockLog)

variable {W : Window} {m : Memory} {d dest n k a : ℕ} {r : Reply n}

/-- The first jump on a rejection lands on the transfer past the load. -/
theorem observe_skip (off : ¬ 0 < m 2) : Observed guarded m [none, none, none] := by
  intro P s hm live place
  have pc : At P s.pc (fragment ctl (.ifPos 2 (lowered (block readOps)) .skip) s.pc) := place
  obtain ⟨head, _, jump, _⟩ := LinftySVP.Algorithm.Structured.Returning.if_parts pc
  let x := testState 2 (s.pc+3) s
  have here : x.pc = s.pc+1 := by simp [x, testState_pc, hm, off]
  have pass : At P x.pc [.const ctl 1, .jmpPos ctl (s.pc+3+(lowered (block readOps)).size)] := by
    rw [here]
    exact jump
  exact (Follows.jump head).append (test_run live head) (Follows.transfer (s := x) rfl pass)

theorem observe_take {v : ℤ} (on : 0 < m 2) (ptr : m 22 = (a : ℤ)) (word : m a = v) :
    Observed guarded m [none, some (.read a v), none] := by
  have fetch : Observed (block readOps) m [some (.read a v), none] := by
    apply Observed.ops _ (by simp [readOps, lower])
    simp [readOps, blockLog, lower, instruction, indirect, ptr, word]
  intro P s hm live place
  have pc : At P s.pc (fragment ctl (.ifPos 2 (lowered (block readOps)) .skip) s.pc) := place
  obtain ⟨head, _, _, take⟩ := LinftySVP.Algorithm.Structured.Returning.if_parts pc
  let x := testState 2 (s.pc+3) s
  have here : x.pc = s.pc+3 := by simp [x, testState_pc, hm, on]
  have arm : At P x.pc (fragment ctl (lowered (block readOps)) x.pc) := by
    rw [here]
    exact take
  exact (Follows.jump head).append (test_run live head) (fetch P x hm rfl arm)

/-- On the false branch even the value of the source pointer is irrelevant. -/
theorem skip_exact (room : ctl < W.hi) (bit : m 2 = 0) (zero : m 23 = 0) :
    ∃ y, Traced W guarded m y 3 readWrites [none, none, none] ∧ y 23 = 0 := by
  have off : ¬ 0 < m 2 := by omega
  have width : bits (m 2) ≤ (W.env 0).width := by rw [bit]; exact Nat.zero_le _
  have tr := Build.Trace.ifNonpos (r := ⟨2, by decide⟩) (a := block readOps)
    off room width (by decide : ctl ∈ readWrites) (Build.Trace.skip W readWrites m)
  exact ⟨_, ⟨⟨tr.steps, tr.frame, tr.writes⟩, rfl, observe_skip off⟩,
    by simp [Finsupp.update_apply, show ctl = 256 from rfl, zero]⟩

theorem take_exact {v : ℤ} (room : 256 < W.hi) (hi : a < W.hi) (bit : m 2 = 1)
    (one : m 20 = 1) (ptr : m 22 = (a : ℤ)) (word : m a = v)
    (width : bits v ≤ (W.env 0).width) :
    ∃ y, Traced W guarded m y 3 readWrites [none, some (.read a v), none] ∧
      y 23 = v ∧ y 22 = ((a+1 : ℕ) : ℤ) := by
  have on : 0 < m 2 := by omega
  have wa : addressBits a ≤ (W.env 0).width := address_word hi.le
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have safe : safeBlock W readOps m := by
    simp [readOps, safeBlock, safeOp, lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, ptr, one, word, wa, w1, width]
    omega
  have wr : writesIn readWrites readOps m := by
    simp [readOps, writesIn, lower, writeAddress, readWrites]
  have path := ExactRun.ofBlock readOps safe wr
  have branch : Build.Trace W readWrites (block readOps) m (evalBlock readOps m) 2 :=
    ⟨path.steps, path.frame, path.writes⟩
  have tr := Build.Trace.ifPos (r := ⟨2, by decide⟩) (b := .skip)
    on room (by change bits (m 2) ≤ _; rw [bit]; exact w1) branch
  refine ⟨_, ⟨⟨tr.steps, tr.frame, tr.writes⟩, rfl, observe_take on ptr word⟩, ?_, ?_⟩ <;>
    simp [readOps, evalBlock, lower, eval, Finsupp.update_apply, ptr, word, one]

/-- The cursor into the reply is live only on acceptance. On rejection
the initialized zero in 23 survives all iterations. -/
structure Source (d j : ℕ) (r : Reply n) (m : Memory) : Prop where
  ptr : ∀ z, r = some z → m 22 = ((d+j : ℕ) : ℤ)
  zero : r = none → m 23 = 0

theorem guard_exact (lay : Layout W.hi d dest n) (i : Fin n) (h : Reading d r m)
    (one : m 20 = 1) (src : Source d i.val r m) (wide : Fits (W.env 0).width r) :
    ∃ y, Traced W guarded m y 3 readWrites (readLog d r i) ∧
      y 23 = r.getD 0 i ∧ Source d (i.val+1) r y := by
  cases r with
  | none =>
    obtain ⟨y, tr, zero⟩ := skip_exact lay.control h.bit (src.zero rfl)
    exact ⟨y, tr, zero, ⟨fun _ he => (by cases he), fun _ => zero⟩⟩
  | some z =>
    have hi := (Nat.add_lt_add_left i.isLt d).trans_le lay.room
    obtain ⟨y, tr, val, ptr⟩ := take_exact lay.control hi h.bit one (src.ptr z rfl)
      (h.cells z rfl i) (wide i)
    exact ⟨y, tr, val, fun _ _ => by rw [← Nat.add_assoc]; exact ptr, fun he => by cases he⟩

def putWrites (a : ℕ) : Finset ℕ := {a, 126, 21}

/-- The old word at the effective destination is never an input operand. -/
theorem put_exact {v : ℤ} (lo : 258 ≤ a) (hi : a < W.hi) (hk : k+1 ≤ W.hi)
    (one : m 20 = 1) (count : m 21 = ((k+1 : ℕ) : ℤ)) (ptr : m 126 = (a : ℤ))
    (val : m 23 = v) (wide : bits v ≤ (W.env 0).width) :
    ∃ y, Traced W (block putOps) m y 3 (putWrites a) [some (.write a v), none, none] ∧
      y a = v ∧ y 126 = ((a+1 : ℕ) : ℤ) ∧ y 21 = (k : ℤ) := by
  have wa : addressBits a ≤ (W.env 0).width := address_word hi.le
  have wk : bits ((k : ℤ)+1) ≤ (W.env 0).width := by
    rw [← Int.natCast_succ]
    exact address_word hk
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := address_word (i := 1) (by omega)
  have ne20 : 20 ≠ a := by omega
  have ne21 : 21 ≠ a := by omega
  have ne126 : 126 ≠ a := by omega
  have safe : safeBlock W putOps m := by
    simp [putOps, safeBlock, safeOp, lower, instruction, eval,
      memoryAddresses, operands, Finsupp.update_apply, ptr, count, val, one, ne20, ne21, ne126,
      wa, wk, w1, wide]
    omega
  have wr : writesIn (putWrites a) putOps m := by
    simp [putOps, writesIn, lower, writeAddress, putWrites, ptr]
  refine ⟨_, ⟨ExactRun.ofBlock putOps safe wr, rfl, ?_⟩, ?_, ?_, ?_⟩
  · apply Observed.ops _ (by simp [putOps, lower])
    simp [putOps, blockLog, lower, instruction, indirect, ptr, val]
  all_goals
    simp [putOps, evalBlock, lower, eval, Finsupp.update_apply, ptr, count, val, one,
      ne20, ne21, ne126, Ne.symm ne21, Ne.symm ne126]

end CVPRelease.ShotStore
