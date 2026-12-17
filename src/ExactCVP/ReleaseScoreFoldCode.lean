import ExactCVP.ReleaseScoreRAM
import ExactCVP.ReleaseOrientProgram
import ExactCVP.ReleaseDenseCoeffProgram

/-!
# Returning code for an optional minimum

210–214 are the scalar score ABI. Register 215 says whether 214 points to
a candidate. Registers 216–218 are the incumbent flag, address and cleared
key. The two flags use 0 and 1. Neither absent payload is an operand.
Only 219 is added as comparison scratch. The taken comparison arm copies
two words in the same number of ticks as the other arm's transfer.
-/

namespace CVPRelease.ScoreFold

open LinftySVP.Algorithm (Memory Program State bits run)
open LinftySVP.Algorithm.Structured (At fragment SameOutside testState testState_pc Op
  transfer transfer_mem transfer_pc run_transfer)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Edge (Fits FitsTable RowAt TableAt ExactRun Observed Log rowView)
open ScoreRAM
open Spec (Basis Coeff)
open CVPBase.Distance (key squared denominator)

open RSA.Machine.Primitives

def copyOps : Ops :=
  [.mul ⟨217, by decide⟩ ⟨214, by decide⟩ ⟨215, by decide⟩,
   .mul ⟨218, by decide⟩ ⟨220, by decide⟩ ⟨215, by decide⟩]

def markOps : Ops := [.const ⟨216, by decide⟩ 1]

def diffOps : Ops :=
  [.sub ⟨219, by decide⟩ ⟨218, by decide⟩ ⟨220, by decide⟩]

def compareText : Text :=
  .seq (block diffOps) (.ifPos ⟨219, by decide⟩ (block copyOps) .skip)

def commitText : Text :=
  .ifPos ⟨216, by decide⟩ compareText (.seq (block copyOps) (block markOps))

/-- One fixed call. The outer test dominates the entire scalar scorer. -/
def updateText : Text :=
  .ifPos ⟨215, by decide⟩ (.seq scoreText commitText) .skip

def updateProgram (pc : ℕ) : Program := fragment ctl (lowered updateText) pc

theorem update_clean : coinFree (lowered updateText) = true := rfl
theorem update_size : (lowered updateText).size = 48 := rfl

def updateWrites : Finset ℕ := scoreWrites ∪ rg 216 4

theorem mem_updateWrites {a : ℕ} :
    a ∈ updateWrites ↔ ((20 ≤ a ∧ a < 30) ∨ a = 202 ∨ a = 220 ∨ a = 256) ∨
      (216 ≤ a ∧ a < 220) := by
  rw [updateWrites, Finset.mem_union, mem_scoreWrites, mem_rg]

theorem update_space : updateWrites.card = 17 := by decide

/-- Addresses are retained even when two equal rows occur at different places. -/
abbrev Row (n : ℕ) := ℕ × Coeff n
abbrev Reply (n : ℕ) := Option (Row n)

variable {n m : ℕ}

def value (a : Reply n) : Option (Coeff n) := a.map Prod.snd

def flag {α : Type} : Option α → ℤ
  | none => 0
  | some _ => 1

/-- The previous occurrence wins any equality, including different rows
of equal squared distance. -/
def advance (B : Basis m n) (t : Fin m → ℚ) : Reply n → Reply n → Reply n
  | a, none => a
  | none, some y => some y
  | some x, some y =>
      if Tiny.score B t y.2 < Tiny.score B t x.2 then some y else some x

def commitTicks : Reply n → ℕ
  | none => 6
  | some _ => 5

def updateTicks (m : ℕ) (a : Reply n) : Reply n → ℕ
  | none => 3
  | some _ => 1 + (scoreTicks m n + commitTicks a)

def commitLog : Reply n → Log
  | none => [none,none,none,none,none,none]
  | some _ => [none,none,none,none,none]

def updateLog (p q : ℕ) (B : Basis m n) (t : Fin m → ℚ) (a : Reply n) : Reply n → Log
  | none => [none,none,none]
  | some y => [none] ++ (scoreLog p q y.1 (clearedX B t) (clearedV B t) y.2 ++ commitLog a)

theorem update_no_stores (p q : ℕ) (B : Basis m n) (t : Fin m → ℚ) (a c : Reply n) :
    stores (updateLog p q B t a c) = [] := by
  cases c with
  | none => rfl
  | some y =>
    rw [updateLog, stores_append, stores_append, scoreLog, stores_append, core_no_stores]
    cases a <;> rfl

section Branch
variable {W : Window} {s y : Memory} {k : ℕ} {F : Finset ℕ} {l : Log}
  {r : Fin 256} {a b : Text}

/-- Include the test tick in the physical log. -/
theorem trace_yes (on : 0 < s r.val) (room : ctl < W.hi)
    (wide : bits (s r.val) ≤ (W.env 0).width) (tr : Traced W a s y k F l) :
    Traced W (.ifPos r a b) s y (1+k) F ([none] ++ l) := by
  have path := Build.Trace.ifPos (r := r) (b := b) on room wide
    (show Build.Trace W F a s y k from ⟨tr.steps, tr.frame, tr.writes⟩)
  refine ⟨⟨path.steps, path.frame, path.writes⟩, ?_, ?_⟩
  · simp only [List.length_append, tr.length, List.length_cons, List.length_nil]
  intro P v mem live placed
  obtain ⟨head, _, _, branch⟩ := LinftySVP.Algorithm.Structured.Returning.if_parts placed
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  let x := testState r.val (v.pc+(lowered b).size+3) v
  have pc : x.pc = v.pc+(lowered b).size+3 := by simp [x, testState_pc, mem, on]
  exact (Chunks.Follows.jump head).append (test_run live head)
    (tr.accesses P x mem rfl (pc ▸ branch))

/-- The nonpositive arm also executes the two-instruction return transfer. -/
theorem trace_no (off : ¬ 0 < s r.val) (room : ctl < W.hi)
    (wide : bits (s r.val) ≤ (W.env 0).width) (ctrl : ctl ∈ F)
    (tr : Traced W b s y k F l) :
    Traced W (.ifPos r a b) s (y.update ctl 1) (1+k+2) F ([none] ++ (l ++ [none,none])) := by
  have path := Build.Trace.ifNonpos (r := r) (a := a) off room wide ctrl
    (show Build.Trace W F b s y k from ⟨tr.steps, tr.frame, tr.writes⟩)
  refine ⟨⟨path.steps, path.frame, path.writes⟩, ?_, ?_⟩
  · rw [List.length_append, List.length_append, tr.length, Nat.add_assoc]
    rfl
  intro P v mem live placed
  obtain ⟨head, branch, back, _⟩ := LinftySVP.Algorithm.Structured.Returning.if_parts placed
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  let x := testState r.val (v.pc+(lowered b).size+3) v
  have pc : x.pc = v.pc+1 := by simp [x, testState_pc, mem, off]
  have here : At P x.pc (fragment ctl (lowered b) x.pc) := pc ▸ branch
  obtain ⟨z, _, pz, lz, body⟩ := tr.steps x mem
  have code : At P z.pc [.const ctl 1, .jmpPos ctl (v.pc+(lowered b).size+3+(lowered a).size)] :=
    by simpa only [pz,pc] using back
  have exec : run P l.length x = PMF.pure z := by
    rw [tr.length]
    exact (body P rfl here _ le_rfl).run
  exact (Chunks.Follows.jump head).append (test_run live head)
    ((tr.accesses P x mem rfl here).append exec (Chunks.Follows.transfer (lz rfl) code))

theorem trace_skip (W : Window) (F : Finset ℕ) (s : Memory) : Traced W .skip s s 0 F [] := by
  have h := Build.Trace.skip W F s
  exact ⟨⟨h.steps, h.frame, h.writes⟩, rfl, fun _ _ _ _ _ _ lt => (Nat.not_lt_zero _ lt).elim⟩

/-- No assumptions on any other register or any array. Only control is written. -/
theorem absent_exact (room : ctl < W.hi) (missing : s 215 = 0) :
    Traced W updateText s (s.update ctl 1) 3 {ctl} [none,none,none] :=
  trace_no (r := ⟨215, by decide⟩) (a := .seq scoreText commitText)
    (by change ¬ 0 < s 215; omega) room (by change bits (s 215) ≤ _; rw [missing]; exact Nat.zero_le _)
    (by simp) (trace_skip ..)

end Branch

#print axioms copyOps
#print axioms markOps
#print axioms diffOps
#print axioms compareText
#print axioms commitText
#print axioms updateText
#print axioms updateProgram
#print axioms update_clean
#print axioms update_size
#print axioms update_space
#print axioms mem_updateWrites
#print axioms trace_no
#print axioms trace_skip
#print axioms absent_exact
#print axioms trace_yes
#print axioms update_no_stores

end CVPRelease.ScoreFold
