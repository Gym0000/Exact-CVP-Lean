import ExactCVP.ReleaseHotSetupRate

/-! # Returning to a real trial host with both filtered positions and all moves -/
namespace CVPRelease.HotSetup

open LinftySVP.Algorithm (Memory State Program run bits addressBits)
open LinftySVP.Algorithm.Structured
open LinftySVP.Layered LinftySVP.Layered.Main LinftySVP.Layered.Main.Impl.Kit
open RSA.RAM.Lib RSA.RAM.Lib.Compose
open Spec (Basis cvpBits)
open ActualTags (queries bitLift)
open TapeRAM (Tape image)
open Edge (ExactRun)

open CVP.Parameters (Schedule hot cold)
open Spec (Coeff)
open Greedy (replay Tapes)
open FlagImage (Stage)
open LargeGate (Main)

variable {m n p F b : ℕ} {A : Basis m n} {t : Fin m → ℚ} {x : Tapes n}
    {us : List (Coeff n)} {s z : State} {sch : Schedule} {P : Program} {w : Tape n}

/-- The short movement list is still the correct prefix of the long one.
Its two lengths and both depths come from the live controller bank. -/
theorem ControllerExit.samples (out : ControllerExit sch s p F A t x us w z)
    (r : Positions.Ready sch A t x us s) :
    GridArgs.Samples (replay A x n).basis sch us z.mem := by
  have same := out.returned.kept.bank
  have prev := r.samples.1
  have short := same 127 (by decide) (by decide)
  have whole := same 105 (by decide) (by decide)
  have rng : 0 < (z.mem 127).toNat ∧ (z.mem 127).toNat ≤ (z.mem 105).toNat := by
    rw [short, whole]; exact prev.range
  have take : us.take (z.mem 127).toNat = GridArgs.coldRows n z.mem := by
    rw [← out.rows.hot, GridArgs.hotRows, GridArgs.coldRows, GridArgs.read_take _ _ _ rng.2]
  refine ⟨out.rows.hot, ?_, ?_, take, ?_, MoveStream.read_length .., rng⟩
  · rw [same 120 (by decide) (by decide)]; exact prev.hotPrefix
  · rw [same 121 (by decide) (by decide), ← take, short, prev.take]; exact prev.coldPrefix
  · rw [whole]; exact prev.fullLength

/-- The candidate arrays are in the old high interval. The pointer and count
of each are in the statically protected direct-register interval. -/
theorem ControllerExit.grids (out : ControllerExit sch s p F A t x us w z)
    (e : Entry p F (replay A x n).basis t s.mem) (r : Positions.Ready sch A t x us s) :
    Positions.firstList z.mem = GridSolve.positions (replay A x n).basis (cold sch n) ∧
    Positions.secondList z.mem = GridSolve.positions (replay A x n).basis (hot sch n) := by
  obtain ⟨v,d,h,old,pass⟩ := r.previous
  obtain ⟨a,f,source,u,input,step,phys⟩ := h.previous
  have hi := (grid input).1.low
  have low : 257 ≤ d := by
    have eq := (phys.frame 212 (by decide)).trans step.pointer
    rw [old, Int.natCast_inj] at eq
    rw [eq, RawCache.dest, RawCache.base]
    omega
  let B := (replay A x n).basis
  have endp : F = GridSwitch.next B sch d := Int.natCast_inj.mp (e.free.symm.trans pass.cursor)
  have layout : GridSwitch.upperBase B sch d = d+2*(GridSwitch.listAt B (cold sch n)).length := rfl
  have top : F = GridSwitch.upperBase B sch d+2*(GridSwitch.listAt B (hot sch n)).length := endp
  have left : WordsAt z.mem d (GridRAM.pack (GridSwitch.listAt B (cold sch n))) := by
    intro i
    have lt := i.isLt.trans_eq (GridRAM.pack_length _)
    exact (out.returned.kept.old (d+i.val) (by omega) (by omega)).trans (pass.coldWords i)
  have right : WordsAt z.mem (GridSwitch.upperBase B sch d)
      (GridRAM.pack (GridSwitch.listAt B (hot sch n))) := by
    intro i
    have lt := i.isLt.trans_eq (GridRAM.pack_length _)
    exact (out.returned.kept.old _ (by omega) (by omega)).trans (pass.hotWords i)
  have bank := out.returned.kept.bank
  rw [Positions.firstList, Positions.secondList, bank 132 (by decide) (by decide),
    bank 131 (by decide) (by decide), bank 115 (by decide) (by decide),
    bank 119 (by decide) (by decide), pass.coldCount, pass.coldBase, pass.hotCount, pass.hotBase]
  simp only [Int.toNat_natCast]
  exact ⟨GridFilter.read_grid left, GridFilter.read_grid right⟩

theorem ControllerExit.turns (out : ControllerExit sch s p F A t x us w z)
    (e : Entry p F (replay A x n).basis t s.mem) (r : Positions.Ready sch A t x us s)
    (search : Warm.Search n PMF) :
    Positions.actual (replay A x n).basis t z.mem search =
      GridOrder.turns (replay A x n).basis t sch us search := by
  obtain ⟨left, right⟩ := out.grids e r
  have eq := (out.samples r).turns_eq t search out.counters
  rw [GridArgs.turns, GridArgs.coldScales, GridArgs.hotScales, out.counters.lower,
    out.counters.upper, Int.toNat_natCast, Int.toNat_natCast] at eq
  rw [Positions.actual, left, right]
  exact eq

/-- A placement example in the actual trial gate. The parameter following
setup is arbitrary and is entered at its own relocated address. -/
def followedBy (after : Main) : Main :=
  fun c S Z pc => code pc ++ after c S Z (pc+820)

theorem sites (after : Main) (sch : Schedule) (S Z : Program) :
    let P := TrialGate.compile (followedBy after) sch S Z
    let pc := TrialGate.start S
    Guest.Placed P pc (code pc) ∧ Guest.Placed P (pc+820) (after sch S Z (pc+820)) := by
  intro P pc
  have site := TrialGate.site (followedBy after) sch S Z
  unfold followedBy at site
  have tail := Compile.placed_right site
  rw [code_length] at tail
  exact ⟨Compile.placed_left site, tail⟩

theorem at_gate (after : Main) (S Z : Program) (full : LinearIndependent ℚ A.col)
    (r : Positions.Ready sch A t x us s) (loc : s.pc = TrialGate.start S) :
    let P := TrialGate.compile (followedBy after) sch S Z
    ∃ p F μ, Entry p F (replay A x n).basis t s.mem ∧
      Stage P s (budget sch (TrialGate.start S) n (cvpBits A t).length) (Draw.fairBits n)
        (ControllerExit sch s p F A t x us) μ ∧
      ∀ e ∈ μ.support, Guest.Placed P e.state.pc (after sch S Z e.state.pc) ∧
        ∀ search : Warm.Search n PMF, Positions.actual (replay A x n).basis t e.state.mem search =
          GridOrder.turns (replay A x n).basis t sch us search := by
  intro P
  obtain ⟨first, next⟩ := sites after sch S Z
  obtain ⟨p,F,μ,e,_,_,stage,_⟩ := positions (P := P) full r (by rw [loc]; exact first)
  rw [loc] at stage
  refine ⟨p,F,μ,e,stage,?_⟩
  intro v hv
  have out := (stage.post v hv).1
  have pc := out.returned.pc
  rw [loc] at pc
  exact ⟨by rw [pc]; exact next, out.turns e r⟩

#print axioms ControllerExit.turns
#print axioms followedBy
#print axioms sites
#print axioms at_gate
end CVPRelease.HotSetup
