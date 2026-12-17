import ExactCVP.Base
import ExactCVP.DrawLaw
import ExactCVP.DrawBlocks
open LinftySVP.Algorithm LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose RSA.Machine.Primitives
namespace Pilot.B

open LinftySVP.Algorithm.LeafComplete.R03.PhysicalVisitPrefix
open LinftySVP.Algorithm.LinkedBounds

/-- State observation for a deterministic block. The full clock and peak are kept. -/
noncomputable def drawExec : Ops → State → State
  | [], s => s
  | op :: ops, s =>
      let o := op.lower bank 0
      drawExec ops (s.advance (instructionCost s.mem o.instruction)
        (s.pc+1) (o.eval s.mem false) false)

private theorem drawExec_run {w : Window} {P : Program} {s : State} {ops : Ops}
    (safe : safeBlock w ops s.mem) (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (lowered (block ops)) s.pc)) :
    run P ops.length s = PMF.pure (drawExec ops s) := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    let c := Deterministic.atom ctl (op.lower bank 0) safe.1
    have first : run P 1 s = PMF.pure (c.result s) := c.correct P s live placed.first
    rw [List.length_cons, Nat.add_comm, run_add, first, PMF.pure_bind]
    exact ih (s := c.result s) safe.2.2 rfl placed.second

theorem DrawBlock.placed {w : Window} {P : Program} {s : State} {ops : Ops}
    {E : Finset ℕ} {post : Memory → Prop} (h : DrawBlock w ops s.mem E post)
    (live : s.halted = false) (atOps : At P s.pc (fragment ctl (lowered (block ops)) s.pc))
    (room : s.pc+(lowered (block ops)).size ≤ P.length) :
    Span w P.length P s (drawExec ops s) ops.length ∧ WritePrefix P s ops.length E ∧
    (drawExec ops s).pc = s.pc+(lowered (block ops)).size ∧ (drawExec ops s).halted = false ∧
    post (drawExec ops s).mem := by
  obtain ⟨z, zm, zpc, zl, path⟩ := Steps.block ops h.safe s rfl
  have span := path P live atOps P.length room
  have same : z = drawExec ops s := by
    apply (PMF.mem_support_pure_iff _ _).mp
    rw [← drawExec_run h.safe live atOps, span.run]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  subst z
  exact ⟨span, prefixIn_block ops h.safe h.writes P s rfl live atOps, zpc, zl live, zm ▸ h.result⟩

theorem drawJump_writes {P : Program} {s : State} {r target : ℕ} {E : Finset ℕ}
    (atJump : P[s.pc]? = some (.jmpPos r target)) : WritePrefix P s 1 E := by
  intro j hj u hu _ i fetched a hit
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  obtain rfl : u = s := (PMF.mem_support_pure_iff _ _).mp hu
  obtain rfl : i = .jmpPos r target := Option.some.inj (fetched.symm.trans atJump)
  cases hit

theorem drawTransfer_writes {P : Program} {s : State} {target : ℕ} {E : Finset ℕ}
    (live : s.halted = false) (placed : At P s.pc [.const ctl 1, .jmpPos ctl target])
    (ctrl : ctl ∈ E) : WritePrefix P s 2 E := by
  have first : P[s.pc]? = some (.const ctl 1) := by simpa using placed 0 (by simp)
  have second : P[(constState s ctl 1).pc]? = some (.jmpPos ctl target) := by
    simpa [constState, FasterSVP.RAM.State.advance] using placed 1 (by simp)
  have path : run P 1 s = PMF.pure (constState s ctl 1) := by
    rw [run_one, step_const P s ctl 1 live first]
  refine writePrefix_append path ?_ (drawJump_writes second)
  intro j hj u hu _ i fetched a hit
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  obtain rfl : u = s := (PMF.mem_support_pure_iff _ _).mp hu
  obtain rfl : i = .const ctl 1 := Option.some.inj (fetched.symm.trans first)
  exact (Option.some.inj hit) ▸ ctrl

/-- Exact law and prefix guarantees for a placed sample, before its continuation. -/
structure DrawRun (w : Window) (P : Program) (s : State) (k : ℕ) (E : Finset ℕ)
    {L : ℕ} (out : (Fin L → Bool) → State) : Prop where
  law : run P k s = (drawUniform (Fin L → Bool)).map out
  bounds : PrefixBounds P s k w.hi (w.env P.length).width
  writes : WritePrefix P s k E
  time : ∀ t, (out t).time ≤ s.time + w.unit P.length * k

namespace DrawRun

variable {w : Window} {P : Program} {s u : State} {i k L : ℕ} {E F : Finset ℕ}
  {out : (Fin L → Bool) → State}

theorem frame (h : DrawRun w P s k E out) (t : Fin L → Bool) :
    SameOutside E s.mem (out t).mem := by
  apply h.writes.frame k le_rfl
  rw [h.law]
  exact (PMF.mem_support_map_iff ..).mpr ⟨t, drawUniform_mem t, rfl⟩

theorem mono (h : DrawRun w P s k E out) (sub : E ⊆ F) : DrawRun w P s k F out :=
  ⟨h.law, h.bounds, writePrefix_mono h.writes sub, h.time⟩

theorem prepend (h : DrawRun w P u k E out) (span : Span w P.length P s u i)
    (written : WritePrefix P s i E) : DrawRun w P s (i+k) E out := by
  refine ⟨by rw [run_add, span.run, PMF.pure_bind, h.law],
    span.prefix.append span.run (fun z hz => (PMF.mem_support_pure_iff _ _).mp hz ▸ h.bounds),
    writePrefix_append span.run written h.writes, ?_⟩
  intro t
  rw [Nat.mul_add]
  have := span.time
  have := h.time t
  omega

theorem empty (span : Span w P.length P s u k) (written : WritePrefix P s k E) :
    DrawRun w P s k E (fun _ : Fin 0 → Bool => u) := by
  refine ⟨?_, span.prefix, written, fun _ => span.time⟩
  rw [span.run]
  exact (PMF.map_const _ _).symm

end DrawRun

end Pilot.B
