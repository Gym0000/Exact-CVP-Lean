import ExactCVP.ReleaseHotFramesRequests
import ExactCVP.ReleaseHotFramesWidth

/-! # The two requests interpreted at the actual LIST entries -/
namespace CVPRelease.HotFrames

open LinftySVP.Algorithm (Program State Memory run bits addressBits)
open LinftySVP.Algorithm.Structured (At SameOutside)
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open TurnStack
open Spill (Reg Checked)
open Spec (Coeff)
open FlagImage (Stage)
open CVPRelease.Flow (Exit)
open scoped RSA.Machine.Primitives

open Spec (Basis)
open ActualTags (queries bitLift)
open HotSetup (Ready shift)
open GridArgs (hotCall)

/-- The returned data alone suffice for any search continuation. -/
noncomputable def consume (n : ℕ) (search : Warm.Search n PMF) (u : Memory) :=
  search (WarmClear.readTag u (u 158).toNat n) (read n u).1 (read n u).2

variable {m n F U G H q b B C w p : ℕ} {P : Program} {x s : State} {L R : Slot}
    {A : Basis m n} {y : Fin m → ℚ} {tag : TapeRAM.Tape n} {us : Rows n}
    {l r : PMF (Rows n)} {ρ : PMF (Exit (Pair n))}

theorem Execution.consume (h : Execution L R P s m F H q w B C (bitLift tag) l r ρ)
    (search : Warm.Search n PMF) :
    (ρ.bind fun e => HotFrames.consume n search e.state.mem) =
      l.bind fun xs => r.bind fun ys => search tag xs ys := by
  have same : (ρ.bind fun e => HotFrames.consume n search e.state.mem) =
      (ρ.map Exit.value).bind fun z => search tag z.1 z.2 := by
    rw [PMF.bind_map]
    apply Flow.bind_on
    intro e he
    obtain ⟨_, out⟩ := (h.stage.post e he).1.result
    rw [HotFrames.consume, out.stock.tag.1, out.read]
    rfl
  rw [same, h.stage.law, ordered, PMF.bind_bind]
  apply Flow.bind_on
  intro xs _
  rw [PMF.bind_map]
  rfl

/-- Interpret each supplied LIST by reading the cleared columns, target,
movement rows and schedule from that slot's entry state. The two scale
arguments are explicit so the controller can choose its convention. -/
theorem hot_calls (ready : Ready true x p U b A y tag s) (lo : 265 ≤ U)
    (rows : HotSetup.Rows p U m us x.mem) (δ scale : ℚ) (pos : 0 < n)
    (room : HotSetup.finish U m n + 18 ≤ H)
    (here : Guest.Placed P s.pc (program L R s.pc))
    (first : ∀ a : State, a.halted = false → a.pc = s.pc+61 →
      LeftStart m (HotSetup.finish U m n) (shift U m n) (bitLift tag) s.mem a.mem →
      Guest.Placed P a.pc (L a.pc) →
      ∃ μ, Stage P a B (request 219 m n a.mem δ scale)
        (Return L a (HotSetup.finish U m n+18) H 8) μ)
    (second : ∀ G xs (a : State), a.halted = false → a.pc = rightPC L s.pc → G+8 ≤ H →
      RightStart m (HotSetup.finish U m n) G (shift U m n) (bitLift tag) s.mem xs a.mem →
      Guest.Placed P a.pc (R a.pc) →
      ∃ μ, Stage P a C (request 232 m n a.mem δ scale) (Return R a (G+8) H 0) μ) :
    let l := hotCall A (queries A y tag).1 RecPlan.fair x.mem δ scale
    let r := hotCall A (queries A y tag).2 RecPlan.fair x.mem δ scale
    let W := max (savedWidth s.mem) (addressBits H)
    ∃ ρ, Execution L R P s m (HotSetup.finish U m n) H (shift U m n) W B C
      (bitLift tag) l r ρ ∧ ρ.map (fun e => read n e.state.mem) = ordered l r ∧
      ∀ search : Warm.Search n PMF, (ρ.bind fun e => consume n search e.state.mem) =
        HotSetup.calls s.mem m n RecPlan.fair search δ scale := by
  have input := cached_input ready lo
  let W := max (savedWidth s.mem) (addressBits H)
  let l := hotCall A (queries A y tag).1 RecPlan.fair x.mem δ scale
  let r := hotCall A (queries A y tag).2 RecPlan.fair x.mem δ scale
  have ls : LeftSlot L P s m (HotSetup.finish U m n) H (shift U m n) W B (bitLift tag) l := by
    intro a _ live pc st site
    obtain ⟨μ, path⟩ := first a live pc st site
    rw [st.request_eq ready rows] at path
    exact ⟨μ, path⟩
  have rs : RightSlot L R P s m (HotSetup.finish U m n) H (shift U m n) W B C
      (bitLift tag) l r := by
    intro _ _ _ _ _ _ ret a _ live pc _ st site
    obtain ⟨μ, path⟩ := second _ _ a live pc ret.back.array.bound st site
    rw [st.request_eq ready rows] at path
    exact ⟨μ, path⟩
  obtain ⟨ρ, path⟩ := execute input pos room (input.fits (by omega) (saved_fits _))
    (le_max_right ..) ready.live here ls rs
  refine ⟨ρ, path, path.read_law, fun search => ?_⟩
  rw [ready.toReturned.calls_eq rows, path.consume]
  rfl

#print axioms Execution.consume
#print axioms hot_calls

end CVPRelease.HotFrames
