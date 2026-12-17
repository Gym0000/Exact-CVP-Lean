import ExactCVP.ReleaseParseText
import RSA.RAM.Lib.Compose.Loop

/-!
# Placed conditional rules for the structured reader

In the false arm the compiler really writes the control cell on the way
past the true arm. The prefix proof includes that write and both jumps.
-/

namespace CVPRelease.Parse.Dynamic

open LinftySVP.Algorithm (Program State Memory bits run_one step_const constState)
open LinftySVP.Algorithm.Structured (At fragment testState testState_pc)
open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib (PrefixIn)
open RSA.RAM.Lib.Compose

variable {P : Program} {s : State} {reg dest k ticks : ℕ} {E : Finset ℕ}
  {w : Window} {r : Fin 256} {yes no : Text} {m u : Memory} {post : Memory → Prop}

private theorem jump_writes (fetch : P[s.pc]? = some (.jmpPos reg dest)) :
    WritePrefix P s 1 E := by
  intro j hj v hv _ i found a hit
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  obtain rfl : v = s := (PMF.mem_support_pure_iff _ _).mp hv
  obtain rfl := Option.some.inj (found.symm.trans fetch)
  cases hit

private theorem transfer_writes (live : s.halted = false) (ctrl : ctl ∈ E)
    (atPC : At P s.pc [.const ctl 1, .jmpPos ctl dest]) : WritePrefix P s 2 E := by
  have first : P[s.pc]? = some (.const ctl 1) := by simpa using atPC 0 (by simp)
  have next : P[(constState s ctl 1).pc]? = some (.jmpPos ctl dest) := atPC 1 (by simp)
  refine writePrefix_append ((run_one P s).trans (step_const P s ctl 1 live first))
    ?_ (jump_writes next)
  intro j hj v hv _ i found a hit
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  obtain rfl : v = s := (PMF.mem_support_pure_iff _ _).mp hv
  obtain rfl := Option.some.inj (found.symm.trans first)
  exact (Option.some.inj hit) ▸ ctrl

private theorem yes_prefix (on : 0 < m r.val) (pre : PrefixIn yes m k E) :
    PrefixIn (.ifPos r yes no) m (1 + k) E := by
  intro P s mem live place
  have atPC : At P s.pc (fragment ctl (.ifPos r.val (lowered yes) (lowered no)) s.pc) := by
    simpa only [LinftySVP.Algorithm.Structured.Named.Stmt.lower, bank_address_zero] using place
  obtain ⟨test, _, _, branch⟩ := LinftySVP.Algorithm.Structured.Returning.if_parts atPC
  let x := testState r.val (s.pc + (lowered no).size + 3) s
  have pc : x.pc = s.pc + (lowered no).size + 3 := by simp [x, testState_pc, mem, on]
  exact writePrefix_append (test_run live test) (jump_writes test)
    (pre P x mem rfl (pc.symm ▸ branch))

private theorem no_prefix (off : ¬ 0 < m r.val) (ctrl : ctl ∈ E)
    (body : Steps w no m u k) (pre : PrefixIn no m k E) :
    PrefixIn (.ifPos r yes no) m (1 + k + 2) E := by
  intro P s mem live place
  have atPC : At P s.pc (fragment ctl (.ifPos r.val (lowered yes) (lowered no)) s.pc) := by
    simpa only [LinftySVP.Algorithm.Structured.Named.Stmt.lower, bank_address_zero] using place
  obtain ⟨test, branch, skip, _⟩ := LinftySVP.Algorithm.Structured.Returning.if_parts atPC
  let x := testState r.val (s.pc + (lowered no).size + 3) s
  have pc : x.pc = s.pc + 1 := by simp [x, testState_pc, mem, off]
  have arm : At P x.pc (fragment ctl (lowered no) x.pc) := pc.symm ▸ branch
  obtain ⟨y, _, pos, running, law⟩ := body x mem
  have pass : At P y.pc [.const ctl 1,
      .jmpPos ctl (s.pc + (lowered no).size + 3 + (lowered yes).size)] := by
    rw [pos, pc]
    exact skip
  rw [Nat.add_assoc]
  exact writePrefix_append (test_run live test) (jump_writes test)
    (writePrefix_append (law P rfl arm _ le_rfl).run (pre P x mem rfl arm)
      (transfer_writes (running rfl) ctrl pass))

theorem positive (on : 0 < m r.val) (room : ctl < w.hi)
    (small : bits (m r.val) ≤ (w.env 0).width) (pay : 1 + k ≤ ticks)
    (body : Runs w yes m k E post) : Runs w (.ifPos r yes no) m ticks E post := by
  obtain ⟨v, j, path, le, value, fr, pre⟩ := body
  exact ⟨v, 1 + j, Steps.ifTrue on room small path, by omega, value, fr, yes_prefix on pre⟩

theorem nonpositive (off : ¬ 0 < m r.val) (room : ctl < w.hi) (ctrl : ctl ∈ E)
    (small : bits (m r.val) ≤ (w.env 0).width) (pay : 1 + k + 2 ≤ ticks)
    (stable : ∀ v, post v → post (v.update ctl 1)) (body : Runs w no m k E post) :
    Runs w (.ifPos r yes no) m ticks E post := by
  obtain ⟨v, j, path, le, value, fr, pre⟩ := body
  exact ⟨_, 1 + j + 2, Steps.ifFalse off room small path, by omega, stable v value,
    fr.update ctrl 1, no_prefix off ctrl path pre⟩

end CVPRelease.Parse.Dynamic

#print axioms CVPRelease.Parse.Dynamic.positive
#print axioms CVPRelease.Parse.Dynamic.nonpositive
