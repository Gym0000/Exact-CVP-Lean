import ExactCVP.ReleaseHotSetupCost

/-!
# A single physical sampling call between two charged deterministic executions

The cut before the draw is shared by every branch. The second cut is the
real tape writer's output, with its actual counters. Each continuation has
its own exact fuel, write prefix, and instruction bill.
-/
namespace CVPRelease.HotSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open ActualTags (queries bitLift)
open TapeRAM (Tape image)
open Edge (ExactRun)

open LinftySVP.Algorithm (run_add)
open TapeRAM (tapeOut tapeTicks)

variable {P : Program} {x a : State} {p F m n b : ℕ} {B : Basis m n} {t : Fin m → ℚ}
    {c : Bool} {y : Tape n → State} {j : Tape n → ℕ}

structure Trace (c : Bool) (P : Program) (x : State) (p F b : ℕ)
    (B : Basis m n) (t : Fin m → ℚ) (a : State) (y : Tape n → State) (j : Tape n → ℕ) : Prop where
  start : CacheRAM.Charged (window F m n b) P x a head 33 33 scratch (Armed p F B t)
  startBill : DenomRAM.Billed P x a 33
  draw : TapeRAM.TapeRun (window F m n b) P a F n
  tapePrefix : PrefixIn TapeRAM.tapeText a.mem (tapeTicks n) (TapeRAM.tapeWrites F n)
  bound : ∀ w, j w ≤ WarmTargets.ticks m n b
  endAt : ∀ w, CacheRAM.Charged (window F m n b) P (tapeOut a w) (y w)
    (suffix c) (tailSize c) (elapsed c m n (j w)) (writes c F m n) (Output c p F b B t w)
  endBill : ∀ w, DenomRAM.Billed P (tapeOut a w) (y w) (elapsed c m n (j w))

theorem trace (e : Source p F B t x.mem) (fields : WarmTargets.Widths b B t)
    (rank : c = true → LinearIndependent ℚ B.col)
    (live : x.halted = false) (here : At P x.pc (image (programText c) x.pc)) :
    ∃ a y j, Trace c P x p F b B t a y j := by
  rw [regroup] at here
  have loc : At P x.pc (image head x.pc) := here.first
  obtain ⟨_, path, armed⟩ := head_exact e b
  obtain ⟨a, start⟩ := CacheRAM.charge path armed head_size live loc
  have mid : At P a.pc (image (.seq TapeRAM.tapeText (suffix c)) a.pc) := by
    rw [start.next]
    exact here.second
  have low := e.low
  have draw := TapeRAM.tape_run (p := F) (by omega) (tape_top F m n b)
    start.result.regs.toArgs start.live (P := P) mid.first
  have each (w : Tape n) : ∃ y j, j ≤ WarmTargets.ticks m n b ∧
      CacheRAM.Charged (window F m n b) P (tapeOut a w) y (suffix c) (tailSize c)
        (elapsed c m n j) (writes c F m n) (Output c p F b B t w) ∧
      DenomRAM.Billed P (tapeOut a w) y (elapsed c m n j) := by
    obtain ⟨_, j, bound, tail, post⟩ := suffix_exact e (handoff e start.result draw w) fields rank
    have site : At P (tapeOut a w).pc (image (suffix c) (tapeOut a w).pc) := by
      rw [draw.call.pc w]
      exact mid.second
    obtain ⟨y, ret⟩ := CacheRAM.charge tail post (tail_size c) (draw.call.live w) site
    exact ⟨y, j, bound, ret, QueryRAM.billed tail (tail_clean c) (draw.call.live w) site
      ret.deterministic ret.live⟩
  choose y j paths using each
  exact ⟨a, y, j, start, QueryRAM.billed path head_clean live loc start.deterministic start.live,
    draw, start.result.tape_prefix low, fun w => (paths w).1, fun w => (paths w).2.1,
    fun w => (paths w).2.2⟩

def duration (c : Bool) (m n j : ℕ) := 33 + tapeTicks n + elapsed c m n j

noncomputable def exits (c : Bool) (m : ℕ) (y : Tape n → State) (j : Tape n → ℕ) :=
  (Draw.fairBits n).map fun w => Flow.Exit.mk w (y w) (duration c m n (j w))

theorem fair_mem (w : Tape n) : w ∈ (Draw.fairBits n).support := by
  rw [← TapeRAM.tapeLaw_fair]
  exact TapeRAM.tapeLaw_mem w

theorem exit_mem (c : Bool) (m : ℕ) (y : Tape n → State) (j : Tape n → ℕ) (w : Tape n) :
    Flow.Exit.mk w (y w) (duration c m n (j w)) ∈ (exits c m y j).support :=
  (PMF.mem_support_map_iff ..).mpr ⟨w, fair_mem w, rfl⟩

namespace Trace
variable (h : Trace c P x p F b B t a y j)
include h

theorem segment : Flow.Segment P x (ticks c m n b) (exits c m y j) := by
  have law : run P (33 + tapeTicks n) x = (Draw.fairBits n).map (tapeOut a) := by
    rw [run_add, h.start.deterministic, PMF.pure_bind, ← TapeRAM.tapeLaw_fair]
    exact h.draw.call.law
  exact WarmTargets.variable_segment law (fun w => (h.endAt w).deterministic)
    (fun w => Nat.add_le_add_right (h.bound w) _)

theorem pc (w : Tape n) : (y w).pc = x.pc + length c := by
  rw [(h.endAt w).next, h.draw.call.pc w, h.start.next]
  cases c <;> rfl

theorem frame (w : Tape n) : SameOutside (writes c F m n) x.mem (y w).mem :=
  ((h.start.frame.mono scratch_sub).trans
    ((h.draw.call.frame (TapeRAM.tapeLaw_mem w)).mono tape_sub)).trans (h.endAt w).frame

theorem clock (hi : 265 ≤ F) (w : Tape n) :
    (y w).time ≤ x.time + price c F m n b x.pc := by
  let U := unitCost F m n b x.pc
  have first : a.time ≤ x.time + U*33 :=
    h.start.cost.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (unit_le (by omega) F m n b)) _)
  have tape : (tapeOut a w).time ≤ a.time + U*tapeTicks n :=
    tape_time h.start.next hi h.start.result.regs.toArgs h.start.live w
  have le : (tapeOut a w).pc + tailSize c ≤ x.pc + 820 := by
    rw [h.draw.call.pc w, h.start.next]
    cases c <;> simp only [tailSize, Bool.false_eq_true, ↓reduceIte] <;> omega
  have cost : (y w).time ≤ (tapeOut a w).time + U*tailTicks c m n b :=
    (h.endAt w).cost.trans (Nat.add_le_add_left (Nat.mul_le_mul (unit_le le F m n b)
      (Nat.add_le_add_right (h.bound w) _)) _)
  change _ ≤ x.time + U * (33 + tapeTicks n + tailTicks c m n b)
  rw [Nat.mul_add, Nat.mul_add]
  omega

/-- Both deterministic sides are library runs at the exact times of this execution. -/
theorem library (w : Tape n) :
    Runs (window F m n b) head x.mem 33 scratch (Armed p F B t) ∧
    PrefixIn head x.mem 33 scratch ∧
    PrefixIn TapeRAM.tapeText a.mem (tapeTicks n) (TapeRAM.tapeWrites F n) ∧
    Runs (window F m n b) (suffix c) (tapeOut a w).mem (elapsed c m n (j w)) (writes c F m n)
      (Output c p F b B t w) ∧
    PrefixIn (suffix c) (tapeOut a w).mem (elapsed c m n (j w)) (writes c F m n) :=
  ⟨h.start.runs, h.start.prefixIn, h.tapePrefix, (h.endAt w).runs, (h.endAt w).prefixIn⟩

end Trace
#print axioms trace
#print axioms Trace.segment
#print axioms Trace.clock
#print axioms Trace.library
end CVPRelease.HotSetup
