import ExactCVP.ReleaseHotSetupGate
import ExactCVP.ReleaseHotSetupHandoff

/-! # Exact masses of physical readbacks and the caller's raw scale convention -/
namespace CVPRelease.HotSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open ActualTags (queries bitLift)
open TapeRAM (Tape image)
open Edge (ExactRun)

open Spec (Coeff)
open scoped ENNReal
open GDD.Prob (map_apply_of_injective)
open GridArgs (ratioAt)
open CVP.Parameters (Schedule)
open Greedy (Tapes replay)

variable {P : Program} {s : State} {p F m n b : ℕ} {B : Basis m n} {t : Fin m → ℚ}
    {c : Bool} {μ : PMF (Flow.Exit (Tape n))}

namespace Execution
variable (h : Execution c P s p F b B t μ)
include h

/-- The law is exact even after forgetting the logical labels, the clock
and every register except the returned shift pointer and its row. -/
theorem row_mass (v : Coeff n) :
    (μ.map (fun e => Edge.rowView e.state.mem (e.state.mem 218).toNat n)) v =
      if ∀ i, v i = 0 ∨ v i = 1 then ((2 : ℝ≥0∞)^n)⁻¹ else 0 := by
  have eq := h.observe (fun u => Edge.rowView u (u 218).toNat n) bitLift
    (fun _ _ r => congrArg Prod.snd r.result.joint)
  rw [eq]
  exact ActualTags.bitLift_mass v

/-- Distinct tags still give distinct memories when the matrix is singular
or the two rational targets happen to agree. Each mass is realized on RAM. -/
theorem memory_mass :
    ∃ read : Tape n → Memory, Function.Injective read ∧
      μ.map (fun e => e.state.mem) = (Draw.fairBits n).map read ∧
      ∀ w, WarmClear.readTag (read w) ((read w) 218).toNat n = w ∧
        (μ.map (fun e => e.state.mem)) (read w) = ((2 : ℝ≥0∞)^n)⁻¹ := by
  obtain ⟨a,y,j,path,rfl⟩ := h.paths
  let read := fun w => (y w).mem
  let dec := fun u : Memory => WarmClear.readTag u (u 218).toNat n
  have inv : Function.LeftInverse dec read := fun w => (path.endAt w).result.tag
  have eq : (exits c m y j).map (fun e => e.state.mem) = (Draw.fairBits n).map read := by
    rw [exits, PMF.map_comp]; rfl
  refine ⟨read, inv.injective, eq, fun w => ⟨inv w, ?_⟩⟩
  rw [eq, map_apply_of_injective _ inv.injective, Draw.fairBits_uniform, Draw.uniform_apply]
  simp

/-- This specialization uses pairs at 152, 154 and 156 for the cold
scale, hot scale and margin. The control words 150 and 151 stay opaque.
The margin equation concerns only the identification of this continuation. -/
theorem warm_from_words {sch : Schedule} {us : List (Coeff n)}
    (rows : Rows p F m us s.mem) (samples : GridArgs.Samples B sch us s.mem)
    (counters : GridArgs.Counters sch n (GridArgs.height B) s.mem)
    (margin : ratioAt s.mem 156 = GridArgs.margin s.mem (ratioAt s.mem 152))
    (search : Warm.Search n PMF) :
    (μ.bind fun e => calls e.state.mem m n RecPlan.fair search
      (ratioAt e.state.mem 156) (ratioAt e.state.mem 154)) =
    Warm.trial B t (ratioAt s.mem 152) (ratioAt s.mem 154) us RecPlan.fair sch search := by
  rw [h.resident_trial rows search 156 154 (by decide) (by decide), margin, counters.margin]
  exact samples.trial_eq t RecPlan.fair counters search _ _

end Execution

/-- A sample remains usable across arbitrary later work which leaves its
allocated data and the descriptor bank in place. No stability of the library
scratch or the old program counter is needed. -/
theorem retain_instance {u v : Memory} {a : ℕ}
    (old : WarmClear.Cleared a B t u)
    (same : ∀ i, a ≤ i → i < WarmClear.afterSide a m n → v i = u i) :
    WarmClear.Cleared a B t v := by
  unfold WarmClear.afterSide WarmClear.scaleAt WarmClear.gramBase WarmClear.scoreBase at same
  refine ⟨fun i => ?_, fun i => ?_, fun j hj i => ?_, ?_⟩
  · have := i.isLt.trans_eq (DenomRAM.after_length B t)
    exact (same _ (by omega) (by omega)).trans (old.fields i)
  · unfold WarmClear.scoreBase
    exact (same _ (by omega) (by omega)).trans (old.integers i)
  · have lt := Edge.flat_bound (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (n+1)) i
    rw [WarmClear.Caches.count_eq] at lt
    change j*m+i.val < m*n+m at lt
    unfold WarmClear.gramBase WarmClear.scoreBase
    exact (same _ (by omega) (by omega)).trans (old.packed j hj i)
  · unfold WarmClear.scaleAt WarmClear.gramBase WarmClear.scoreBase
    exact (same _ (by omega) (by omega)).trans old.scale

/-- Data for the second instance and search shift. The first instance,
first cache, temporary targets, residuals and original tape can be reused. -/
def forSecond (s : Memory) (m n : ℕ) : Finset ℕ :=
  {218,232,234} ∪ rg (s 218).toNat n ∪
    Finset.Ico (s 232).toNat (WarmClear.afterSide (s 232).toNat m n) ∪
    rg (s 234).toNat (CacheRAM.cells n)

/-- Handoff after any first builder that preserved these words. Movement
rows and schedule arguments are accounted for separately by Rows and Counters. -/
theorem second_call {w : Tape n} {z : State} {v : Memory}
    (r : Ready true s p F b B t w z) (full : LinearIndependent ℚ B.col)
    (same : ∀ i ∈ forSecond z.mem m n, v i = z.mem i) :
    Side (v 232).toNat B (queries B t w).2 v ∧
    Gram (v 232).toNat (v 234).toNat B (queries B t w).2 v ∧
    WarmClear.readTag v (v 218).toNat n = w ∧
    WordsAt v (v 218).toNat (List.ofFn (bitLift w)) := by
  have out := r.result
  simp only [forSecond, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    mem_rg, Finset.mem_Ico, out.ptr.lift, out.ptr.right, out.ptr.second, Int.toNat_natCast] at same
  have ptr (i : ℕ) (hi : i = 218 ∨ i = 232 ∨ i = 234) := same i (.inl (.inl (.inl hi)))
  have old := retain_instance (v := v) out.right (fun i l u => same i (.inl (.inr ⟨l,u⟩)))
  have cache := WarmClear.Caches.keep_cache (out.cached rfl).second (u := v)
    (fun i l u => same i (.inr ⟨l,u⟩))
  rw [ptr 232 (by decide), ptr 234 (by decide), ptr 218 (by decide),
    out.ptr.right, out.ptr.second, out.ptr.lift, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast]
  have row : Edge.RowAt v (shift F m n) (bitLift w) := by
    intro i
    exact (same _ (.inl (.inl (.inr ⟨by omega, by omega⟩)))).trans (out.lift i)
  refine ⟨side old, gram old cache full, ?_, Edge.rowAt_iff_words.mp row⟩
  funext i
  rw [WarmClear.readTag, row i, bitLift]
  cases w i <;> decide

#print axioms Execution.row_mass
#print axioms Execution.memory_mass
#print axioms Execution.warm_from_words
#print axioms second_call
end CVPRelease.HotSetup
