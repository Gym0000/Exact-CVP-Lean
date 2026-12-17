import ExactCVP.ReleaseHotSetupController

/-!
# The two future list calls

Only the semantic continuation is specified here. The two calls use their
own materialized instances, the same stored movement rows, the same hot
scale and the same margin. The search sees the tag read from the integer row.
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

open Spec (Coeff)
open GridArgs (hotCall hotTrial ratioAt)
open WarmClear (readBasis readTarget readTag)

variable {p F m n b : ℕ} {s z : State} {B : Basis m n} {t : Fin m → ℚ} {w : Tape n}
  {c : Bool} {P : Program} {μ : PMF (Flow.Exit (Tape n))} {us : List (Coeff n)}

/-- No width or sign premise is needed even for a noncanonical pair of words. -/
theorem Returned.ratio (r : Returned c s p F b B t w z) {i : ℕ} (l : 150 ≤ i) (u : i ≤ 156) :
    ratioAt z.mem i = ratioAt s.mem i := by
  rw [GridArgs.ratioAt_eq, GridArgs.ratioAt_eq, r.kept.trial _ l (by omega),
    r.kept.trial _ (by omega) (by omega)]

theorem Returned.counters {sch : CVP.Parameters.Schedule} {H : ℕ}
    (r : Returned c s p F b B t w z) (h : GridArgs.Counters sch n H s.mem) :
    GridArgs.Counters sch n H z.mem :=
  ⟨(r.kept.bank _ (by decide) (by decide)).trans h.upper,
    (r.kept.bank _ (by decide) (by decide)).trans h.lower,
    (r.kept.bank _ (by decide) (by decide)).trans h.tags,
    (r.kept.bank _ (by decide) (by decide)).trans h.hotTable,
    (r.kept.bank _ (by decide) (by decide)).trans h.coldTable,
    (r.kept.bank _ (by decide) (by decide)).trans h.trials,
    (r.kept.bank _ (by decide) (by decide)).trans h.forest,
    (r.kept.bank _ (by decide) (by decide)).trans h.shorter⟩

section
variable {M : Type → Type} [Monad M]

def calls (s : Memory) (m n : ℕ) (supply : RecPlan.SupplyBits M)
    (search : Warm.Search n M) (δ q : ℚ) : M (Coeff n) :=
  let l := (s 219).toNat
  let r := (s 232).toNat
  hotCall (readBasis s l m n) (readTarget s l m n) supply s δ q >>= fun xs =>
  hotCall (readBasis s r m n) (readTarget s r m n) supply s δ q >>= fun ys =>
    search (readTag s (s 218).toNat n) xs ys

theorem Returned.hot (r : Returned c s p F b B t w z) (rows : Rows p F m us s.mem)
    (v : Fin m → ℚ) (supply : RecPlan.SupplyBits M) (δ q : ℚ) :
    hotCall B v supply z.mem δ q = hotCall B v supply s.mem δ q := by
  rw [hotCall, hotCall, (rows.keep r).hot, rows.hot,
    r.kept.bank 120 (by decide) (by decide), r.kept.bank 123 (by decide) (by decide),
    r.kept.bank 126 (by decide) (by decide)]

theorem Returned.calls_eq (r : Returned c s p F b B t w z) (rows : Rows p F m us s.mem)
    (supply : RecPlan.SupplyBits M) (search : Warm.Search n M) (δ q : ℚ) :
    calls z.mem m n supply search δ q =
      (hotCall B (queries B t w).1 supply s.mem δ q >>= fun xs =>
       hotCall B (queries B t w).2 supply s.mem δ q >>= fun ys => search w xs ys) := by
  obtain ⟨left, right⟩ := r.result.sides
  simp only [calls, left.basis, left.query, right.basis, right.query, r.result.tag,
    r.hot rows _ supply δ q]

end

namespace Execution
variable (h : Execution c P s p F b B t μ)
include h

/-- This continuation allows external parameters but obtains the tag,
common basis and both targets from the exit memory. -/
theorem trial (u v : ℚ) (moves : List (Coeff n)) (sch : CVP.Parameters.Schedule)
    (search : Warm.Search n PMF) :
    (μ.bind fun e => WarmClear.builders e.state.mem (e.state.mem 218).toNat m n
      u v moves RecPlan.fair sch search) = Warm.trial B t u v moves RecPlan.fair sch search := by
  refine h.bind (fun a => WarmClear.builders a (a 218).toNat m n u v moves RecPlan.fair sch search)
    (Warm.atTag B t u v moves RecPlan.fair sch search) ?_
  intro w z r
  rw [r.result.ptr.lift, Int.toNat_natCast]
  cases c
  · exact (r.result.warm_clear rfl).atTag u v moves RecPlan.fair sch search
  · exact (r.result.complete rfl).atTag u v moves RecPlan.fair sch search

/-- Binding the memory-driven requests to the physical exit law gives the
original controller trial. The two requests do not redraw the shift. -/
theorem controller_trial (rows : Rows p F m us s.mem)
    (search : Warm.Search n PMF) (δ q : ℚ) :
    (μ.bind fun e => calls e.state.mem m n RecPlan.fair search δ q) =
      hotTrial B t RecPlan.fair s.mem search δ q := by
  unfold hotTrial
  exact h.bind (fun a => calls a m n RecPlan.fair search δ q) _
    (fun _ _ r => r.calls_eq rows RecPlan.fair search δ q)

/-- The caller can choose the two pair offsets inside its eight-word bank.
For a trial with scale at 154 and margin at 156 take i=156 and j=154. -/
theorem resident_trial (rows : Rows p F m us s.mem) (search : Warm.Search n PMF)
    (i j : ℕ) (hi : 150 ≤ i ∧ i ≤ 156) (hj : 150 ≤ j ∧ j ≤ 156) :
    (μ.bind fun e => calls e.state.mem m n RecPlan.fair search
      (ratioAt e.state.mem i) (ratioAt e.state.mem j)) =
      hotTrial B t RecPlan.fair s.mem search (ratioAt s.mem i) (ratioAt s.mem j) := by
  rw [← h.controller_trial rows search]
  apply Flow.bind_on
  intro e he
  have out := (h.stage.post e he).1
  rw [out.ratio hi.1 hi.2, out.ratio hj.1 hj.2]

end Execution

#print axioms calls
#print axioms Returned.calls_eq
#print axioms Execution.trial
#print axioms Execution.controller_trial
#print axioms Execution.resident_trial
end CVPRelease.HotSetup
