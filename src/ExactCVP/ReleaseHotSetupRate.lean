import ExactCVP.ReleaseHotSetupCalls

/-! # Charging the stage to the original instance before greedy replay -/
namespace CVPRelease.HotSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open ActualTags (queries bitLift)
open TapeRAM (Tape image)
open Edge (ExactRun)

open CVP.Parameters (Schedule Cost Fits HasRate)
open LinkRate (rank_rate length_rate const_rate scale_rate mul_zero_rate)
open GramRebase (stageWidth stage_rate)
open Greedy (replay Tapes)
open Spec (Coeff)
open FlagImage (Stage)

def budget (sch : Schedule) (pc : ℕ) : Cost := fun n L =>
  polynomial true L n (stageWidth L) (FilterPrice.pointers sch n L + pc.size + L + 2*n + 16)

variable {m n p F b : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {s : State} {sch : Schedule} {P : Program} {ρ δ : ℝ}

theorem rate (fit : Fits sch ρ δ) (pc : ℕ) : HasRate (budget sch pc) 0 := by
  have k := const_rate
  have r := rank_rate
  have L := length_rate
  have a := ((((FilterPrice.pointers_rate fit).add (k pc.size)).add L).add
    (scale_rate 2 r)).add (k 16)
  have l := (mul_zero_rate L r).add L
  have N := r.add (k 1)
  have f := stage_rate.add (k 2)
  have w := (mul_zero_rate N f).add (k 1)
  have d := mul_zero_rate (l.add (k 1)) w
  have g := (((d.add (mul_zero_rate N N)).add (mul_zero_rate N (L.add (scale_rate 2 d))))).add (k 1)
  have word := ((((w.add d).add (scale_rate 3 g)).add a).add (k 3))
  have unit := ((k 1).add (scale_rate 3 a)).add (SvcRate.pow_rate word 2)
  have half := ((k 1).add (mul_zero_rate r f)).add (k 1)
  have row := ((k 78).add (scale_rate 16 r)).add (scale_rate 12 (half.add w))
  have clear := ((scale_rate 13 r).add (scale_rate 122 l)).add (k 145)
  have warm := ((k 2).add (((scale_rate 8 r).add (k 8)).add
    ((mul_zero_rate L row).add (k 3)))).add clear
  have i := scale_rate 16 (mul_zero_rate N L)
  have j := mul_zero_rate (mul_zero_rate r N) ((scale_rate 23 L).add (k 17))
  have z := scale_rate 10 L
  have h := mul_zero_rate (scale_rate 2 r) (z.add (k 24))
  have tail := (mul_zero_rate (mul_zero_rate r r) (z.add (k 13))).add
    (mul_zero_rate r (z.add (k 25)))
  have gram := ((((i.add j).add h).add (scale_rate 2 tail)).add (k 95))
  exact mul_zero_rate unit (((k 44).add warm).add gram)

theorem budget_bound (full : LinearIndependent ℚ A.col)
    (cap : F.size ≤ FilterPrice.pointers sch n (cvpBits A t).length) (pc : ℕ) :
    price true F m n (stageWidth (cvpBits A t).length) pc ≤
      budget sch pc n (cvpBits A t).length := by
  have hm := (InputBounds.input full t).rows
  apply (price_bound ..).trans
  simp only [budget, polynomial, ↓reduceIte]
  gcongr

/-- One stage from the exact replay wire. No success assumption on the
greedy choices, and no width hypothesis on either shifted rational vector. -/
theorem replay_execution (full : LinearIndependent ℚ A.col)
    (e : Entry p F (replay A x n).basis t s.mem)
    (live : s.halted = false) (here : Guest.Placed P s.pc (code s.pc)) :
    ∃ μ, Execution true P s p F (stageWidth (cvpBits A t).length) (replay A x n).basis t μ := by
  have rank := (Greedy.replay_represents A x full n).independent
  obtain ⟨_, _, _, path⟩ := trace (c := true) e.source (replay_widths full t x)
    (fun _ => rank) live (P := P) here
  exact ⟨_, path.execute e⟩

/-- A controller exit includes the original rows under the restored pointer,
the unchanged schedule counters and the entire pair of new cache views. -/
structure ControllerExit (sch : Schedule) (s : State) (p F : ℕ) (A : Basis m n)
    (t : Fin m → ℚ) (x : Tapes n) (us : List (Coeff n)) (w : Tape n) (z : State) : Prop where
  returned : Returned true s p F (stageWidth (cvpBits A t).length) (replay A x n).basis t w z
  rows : Rows p (finish F m n) m us z.mem
  counters : GridArgs.Counters sch n (GridArgs.height (replay A x n).basis) z.mem
  well : LinftySVP.Algorithm.WellFormed z
  peak : z.peak ≤ s.peak + 2*budget sch s.pc n (cvpBits A t).length

/-- Specialization at the public trial gate. The bind gives the continuation
from the resident scale and margin pairs. -/
theorem positions (full : LinearIndependent ℚ A.col) (r : Positions.Ready sch A t x us s)
    (here : Guest.Placed P s.pc (code s.pc)) :
    ∃ p F μ, Entry p F (replay A x n).basis t s.mem ∧ Rows p F m us s.mem ∧
      Execution true P s p F (stageWidth (cvpBits A t).length) (replay A x n).basis t μ ∧
      Stage P s (budget sch s.pc n (cvpBits A t).length) (Draw.fairBits n)
        (ControllerExit sch s p F A t x us) μ ∧
      ∀ search : Warm.Search n PMF,
        (μ.bind fun e => calls e.state.mem m n RecPlan.fair search
          (GridArgs.ratioAt e.state.mem 156) (GridArgs.ratioAt e.state.mem 154)) =
          GridArgs.hotTrial (replay A x n).basis t RecPlan.fair s.mem search
            (GridArgs.ratioAt s.mem 156) (GridArgs.ratioAt s.mem 154) := by
  obtain ⟨p,F,e,rows,cap⟩ := controller r
  obtain ⟨μ,h⟩ := replay_execution full e r.live here
  have le := budget_bound full cap s.pc
  refine ⟨p,F,μ,e,rows,h,⟨h.stage.segment.weaken le,h.stage.law,?_⟩,
    fun search => h.resident_trial rows search 156 154 (by decide) (by decide)⟩
  intro v hv
  obtain ⟨ret, clock⟩ := h.stage.post v hv
  have peak := ret.peak
  rw [TapeRAM.baseline_eq r.well] at peak
  exact ⟨⟨ret, rows.keep ret, ret.counters r.samples.2, ret.well r.well,
    peak.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 le) _)⟩,
    clock.trans (Nat.add_le_add_left le _)⟩

#print axioms rate
#print axioms budget_bound
#print axioms replay_execution
#print axioms positions
end CVPRelease.HotSetup
