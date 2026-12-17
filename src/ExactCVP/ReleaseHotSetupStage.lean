import ExactCVP.ReleaseHotSetupRun

/-! # A fair, live stage with a reusable controller state -/
namespace CVPRelease.HotSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open ActualTags (queries bitLift)
open TapeRAM (Tape image)
open Edge (ExactRun)

open LinftySVP.Algorithm (WellFormed space)
open CVPRelease.Flow (Exit Segment)
open FlagImage (Stage)

variable {P : Program} {x a : State} {p F m n b : ℕ} {B : Basis m n} {t : Fin m → ℚ}
    {c : Bool} {y : Tape n → State} {j : Tape n → ℕ} {μ : PMF (Exit (Tape n))}

structure Returned (c : Bool) (x : State) (p F b : ℕ) (B : Basis m n) (t : Fin m → ℚ)
    (w : Tape n) (z : State) : Prop where
  live : z.halted = false
  pc : z.pc = x.pc + length c
  result : Output c p F b B t w z.mem
  kept : Preserved c p F B t x.mem z.mem
  again : Entry p (cursor c F m n) B t z.mem
  peak : z.peak ≤ TapeRAM.baseline x + 2 * price c F m n b x.pc
  space : space z.mem ≤ TapeRAM.baseline x + 2 * price c F m n b x.pc
  well : WellFormed x → WellFormed z

/-- Stage records the law and charge. The trace additionally retains the
individual durations and the exact RAM certificates before and after the draw. -/
structure Execution (c : Bool) (P : Program) (x : State) (p F b : ℕ)
    (B : Basis m n) (t : Fin m → ℚ) (μ : PMF (Exit (Tape n))) : Prop where
  stage : Stage P x (price c F m n b x.pc) (Draw.fairBits n) (Returned c x p F b B t) μ
  segment : Segment P x (ticks c m n b) μ
  paths : ∃ a y j, Trace c P x p F b B t a y j ∧ μ = exits c m y j

theorem Trace.execute (h : Trace c P x p F b B t a y j) (e : Entry p F B t x.mem) :
    Execution c P x p F b B t (exits c m y j) := by
  refine ⟨⟨h.segment.weaken (ticks_le ..), ?_, ?_⟩, h.segment, a, y, j, h, rfl⟩
  · rw [exits, PMF.map_comp]; exact PMF.map_id _
  · intro v hv
    obtain ⟨w, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
    have mem : y w ∈ (run P (duration c m n (j w)) x).support :=
      h.segment.physical _ (exit_mem c m y j w)
    have paid := h.clock e.low w
    have growth := TapeRAM.run_growth mem
    have cap : TapeRAM.baseline (y w) ≤ TapeRAM.baseline x + 2*price c F m n b x.pc := by omega
    have out := (h.endAt w).result
    exact ⟨⟨(h.endAt w).live, h.pc w, out, preserve e (h.frame w), reenter e (h.frame w) out,
      (le_max_left ..).trans cap, (le_max_right ..).trans cap,
      fun hw => Verdict.run_wellFormed P _ hw mem⟩, paid⟩

/-- Entry at an arbitrary host PC. The analysis width comes from the
original encoding. It is never an argument to the machine. -/
theorem execute (e : Entry p F B t x.mem) (rank : c = true → LinearIndependent ℚ B.col)
    (live : x.halted = false) (here : Guest.Placed P x.pc (image (programText c) x.pc)) :
    ∃ μ, Execution c P x p F (cvpBits B t).length B t μ := by
  obtain ⟨_, _, _, path⟩ := trace e.source (WarmTargets.field_widths B t) rank live (P := P) here
  exact ⟨_, path.execute e⟩

namespace Execution
variable (h : Execution c P x p F b B t μ)
include h

theorem reaches (w : Tape n) :
    ∃ z k, Flow.Exit.mk w z k ∈ μ.support ∧ z ∈ (run P k x).support ∧
      k ≤ ticks c m n b ∧ Returned c x p F b B t w z ∧ z.time ≤ x.time + price c F m n b x.pc := by
  have mem := fair_mem w
  rw [← h.stage.law, PMF.mem_support_map_iff] at mem
  obtain ⟨⟨v,z,k⟩, hz, eq⟩ := mem
  change v = w at eq
  subst v
  exact ⟨z, k, hz, h.segment.physical _ hz, h.segment.bounded _ hz, h.stage.post _ hz⟩

theorem resume (N : ℕ) (enough : ticks c m n b ≤ N) :
    run P N x = μ.bind (fun v => run P (N-v.ticks) v.state) := h.segment.resume N enough

theorem fresh :
    μ.map Exit.value = RecPlan.fair n := by rw [h.stage.law, Draw.fairBits_uniform]; rfl

/-- Push any memory observer through the actual branch law. -/
theorem observe {α : Type} (read : Memory → α) (value : Tape n → α)
    (correct : ∀ w z, Returned c x p F b B t w z → read z.mem = value w) :
    μ.map (fun v => read v.state.mem) = (Draw.fairBits n).map value := by
  obtain ⟨a, y, j, hpath, eq⟩ := h.paths
  subst μ
  rw [exits, PMF.map_comp]
  apply congrArg (PMF.map · (Draw.fairBits n))
  funext w
  exact correct w (y w) (h.stage.post _ (exit_mem c m y j w)).1

theorem bind {α : Type} (f : Memory → PMF α) (g : Tape n → PMF α)
    (correct : ∀ w z, Returned c x p F b B t w z → f z.mem = g w) :
    (μ.bind fun v => f v.state.mem) = (RecPlan.fair n).bind g := by
  rw [← h.fresh, PMF.bind_map]
  exact Flow.bind_on fun v hv => correct v.value v.state (h.stage.post v hv).1

end Execution

#print axioms Trace.execute
#print axioms execute
#print axioms Execution.reaches
#print axioms Execution.observe
#print axioms Execution.bind
end CVPRelease.HotSetup
