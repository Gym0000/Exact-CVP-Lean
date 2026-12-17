import ExactCVP.ReleaseTurnStackLibrary

/-! # Arbitrarily many nested callers

The list of banks is static and the positions of their frames are computed by
the machine. The proof keeps the memories only to state which values come back.
-/

namespace CVPRelease.TurnStack

open LinftySVP.Algorithm (Program State Memory run run_add bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside fragment fragment_length Op)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spill (Reg Checked)

open CVPRelease.Flow (Exit Segment)
open FlagImage (Stage)
open Spec (Coeff)
open OrientFork (Resident)


def stack : List (List Reg) → Text → Text
  | [], body => body
  | rs :: rest, body => call rs (stack rest body)

def frontier : ℕ → List (List Reg) → ℕ
  | F, [] => F
  | F, rs :: rest => frontier (top F rs) rest

def depthTicks : List (List Reg) → ℕ
  | [] => 0
  | rs :: rest => ticks rs + depthTicks rest

theorem stack_size (banks : List (List Reg)) (body : Text) :
    (lowered (stack banks body)).size = 2 * depthTicks banks + (lowered body).size := by
  induction banks with
  | nil => simp [stack, depthTicks]
  | cons rs rest ih => rw [stack, call_size, ih, depthTicks]; omega

/-- Physical entry history. Each step includes an actual paid execution. -/
inductive Descent (P : Program) : List (List Reg) → ℕ → State → State → Prop
  | nil (s F) : Descent P [] F s s
  | cons {rs rest F s a b} :
    Paid P (pushOps rs) (top F rs) (width rs s.mem) (pushWrites F rs) s a →
    Pushed F rs s.mem a.mem → Descent P rest (top F rs) a b → Descent P (rs :: rest) F s b

variable {P : Program} {s a b : State} {F n B : ℕ} {banks : List (List Reg)}
    {p : PMF (Coeff n)} {body : Text} {μ : PMF (Exit (Coeff n))}

theorem Descent.real (h : Descent P banks F s b) :
    b.pc = s.pc + depthTicks banks ∧ run P (depthTicks banks) s = PMF.pure b := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons pre _ _ ih =>
    rw [depthTicks, ih.1, pre.next, push_length, Nat.add_assoc,
      run_add, ← push_length, pre.run_eq, PMF.pure_bind]
    exact ⟨rfl, ih.2⟩

/-- A call tree records the guest of every layer, including its marginal,
per-exit clock, ticks and exact restored bank. -/
inductive Layers (P : Program) (body : Text) (p : PMF (Coeff n)) :
    List (List Reg) → ℕ → State → ℕ → PMF (Exit (Coeff n)) → Prop
  | leaf {F B : ℕ} {s : State} {μ : PMF (Exit (Coeff n))} :
    Stage P s B p (Ends body s F) μ → Layers P body p [] F s B μ
  | step {F B : ℕ} {rs : List Reg} {rest : List (List Reg)} {s a : State} {μ ν : PMF (Exit (Coeff n))} :
    Layers P body p rest (top F rs) a B μ →
    CallRun P rs (stack rest body) s F p a B μ ν →
    Layers P body p (rs :: rest) F s (allowance F rs (width rs s.mem) B (returnWidth μ)) ν

theorem Layers.stage (h : Layers P body p banks F s B μ) :
    Stage P s B p (Ends (stack banks body) s F) μ := by
  cases h with
  | leaf g => exact g
  | step _ g => exact g.guest_again

theorem Layers.duration (h : Layers P body p banks F s B μ)
    (e : Exit (Coeff n)) (he : e ∈ μ.support) :
    ∃ z k, Descent P banks F s z ∧ ∃ y ∈ (run P k z).support,
      Ends body z (frontier F banks) e.value y ∧
      e.ticks = depthTicks banks + k + depthTicks banks := by
  induction h generalizing e with
  | leaf guest =>
    exact ⟨_, e.ticks, .nil _ _, _, guest.segment.physical _ he, (guest.post e he).1,
      by simp [depthTicks]⟩
  | step _ callRun ih =>
    obtain ⟨g, hg, val, tick, _, _⟩ := callRun.trace e he
    obtain ⟨z, k, path, y, hy, result, eq⟩ := ih g hg
    refine ⟨z, k, .cons callRun.first callRun.saved path, y, hy, val.symm ▸ result, ?_⟩
    rw [depthTicks, tick, eq]
    omega

/-- The innermost guest sees the true frontier and may use all storage
below 265 apart from the anchor. No condition on its intermediate states. -/
theorem stack_stage (ok : ∀ rs ∈ banks, Valid rs) (entry : Entry F s.mem)
    (live : s.halted = false) (here : At P s.pc (code (stack banks body) s.pc))
    (middle : ∀ z, Descent P banks F s z → Entry (frontier F banks) z.mem →
      z.halted = false → At P z.pc (code body z.pc) →
      ∃ B μ, Stage P z B p (Ends body z (frontier F banks)) μ) :
    ∃ B μ, Layers P body p banks F s B μ := by
  induction banks generalizing F s with
  | nil =>
    obtain ⟨B, μ, g⟩ := middle s (.nil _ _) entry live here
    exact ⟨B, μ, .leaf g⟩
  | cons rs rest ih =>
    have valid := ok rs List.mem_cons_self
    rw [stack] at here
    obtain ⟨put, site, last⟩ := split_site here
    obtain ⟨a, pre, saved⟩ := push_placed valid entry.high entry.cursor live put
    rw [← pre.next] at site last
    obtain ⟨B, μ, sub⟩ := ih (fun _ hr => ok _ (List.mem_cons_of_mem _ hr))
      (saved.entry entry.clean) pre.live site (fun z d => middle z (.cons pre saved d))
    obtain ⟨ν, done⟩ := close_call valid pre saved sub.stage last
    exact ⟨_, ν, .step sub done⟩

#print axioms stack
#print axioms Descent.real
#print axioms Layers.stage
#print axioms Layers.duration
#print axioms stack_stage

end CVPRelease.TurnStack
