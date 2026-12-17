import ExactCVP.ReleaseTurnStackTrace

/-! # Library composition, with the guest's own footprint in the union -/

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


variable {F H B n k w : ℕ} {m a b : Memory} {W : Window} {body : Text} {rs : List Reg}
    {E : Finset ℕ} {x : Coeff n} {post : Memory → Prop}

/-- A deterministic guest may include the whole protected region in E.
Only the memory it actually returns must satisfy Returned. -/
theorem call_runs (ok : Valid rs) (entry : Entry F m) (room : top F rs ≤ W.hi)
    (fit : width rs m ≤ W.width)
    (middle : ∀ a, Pushed F rs m a → Entry (top F rs) a →
      Runs W body a k E (fun b => Returned (top F rs) a x b ∧ bits (b 225) ≤ W.width ∧ post b)) :
    Runs W (call rs body) m (ticks rs + (k + ticks rs))
      (pushWrites F rs ∪ (E ∪ popWrites rs))
      (fun v => Resumed F rs m x v ∧ ∃ b, post b ∧ Popped rs m b v) := by
  apply (push_runs ok entry room fit).1.seq
  rintro a _ ⟨saved, space⟩
  apply (middle a saved space).seq
  rintro b _ ⟨out, front, result⟩
  apply (pop_runs ok saved out room fit front).1.result
  rintro v _ ⟨fr, done⟩
  exact ⟨done, b, result, fr⟩

theorem bridge_runs (hi : 265 ≤ H) (room : H < W.hi) (base : m 129 = (H : ℤ))
    (wide : bits (m 257) ≤ W.width)
    (middle : ∀ a, Backed H m a →
      Runs W body a k E (fun b => SwitchExit H a b ∧ Resident (H+1) x b ∧ post b)) :
    Runs W (bridge body) m (5 + (k + 5)) (backupWrites H ∪ (E ∪ recoverWrites))
      (fun v => Returned H m x v ∧ ∃ b, post b ∧ SameOutside recoverWrites b v) := by
  apply (backup_runs hi room base wide).1.seq
  intro a _ saved
  apply (middle a saved).seq
  rintro b _ ⟨g, row, result⟩
  apply (recover_runs saved g row room wide).1.result
  exact fun _ fr out => ⟨out, b, result, fr⟩

/-- An empty frame still needs one address for its link. The upper bound
uses the maximum of the parent, caller data and return-pointer widths. -/
def overhead (count w A : ℕ) :=
  2 * ((1 + 3*A + (w+A+3)^2) * (8 + 3*count))

theorem allowance_le (F : ℕ) (rs : List Reg) (w B R : ℕ) :
    allowance F rs w B R ≤ B + overhead rs.length (max w R) (addressBits (top F rs)) := by
  have sub : cost (top F rs) w (ticks rs) ≤ cost (top F rs) (max w R) (ticks rs) := by
    unfold cost
    gcongr
    exact le_max_left ..
  change _ ≤ B + 2 * cost (top F rs) (max w R) (ticks rs)
  unfold allowance
  omega

variable {P : Program} {s z : State} {p : PMF (Coeff n)} {μ ν : PMF (Exit (Coeff n))}

/-- End-to-end observation with the same supported guest exit. The middle
charge is the actual clock difference, independent of the number of ticks. -/
theorem CallRun.account (h : CallRun P rs body s F p z B μ ν) (ok : Valid rs)
    (e : Exit (Coeff n)) (he : e ∈ ν.support) :
    ∃ g ∈ μ.support, e.value = g.value ∧ e.ticks = ticks rs + (g.ticks + ticks rs) ∧
      e.state.time = s.time + Clear.blockCharge (pushOps rs) s.mem +
        (g.state.time - z.time) + Clear.blockCharge (popOps rs) g.state.mem ∧
      e.state.time ≤ s.time + (g.state.time - z.time) +
        overhead rs.length (max (width rs s.mem) (bits (g.state.mem 225))) (addressBits (top F rs)) ∧
      e.state.mem 217 = g.state.mem 217 ∧ e.state.mem 225 = g.state.mem 225 ∧
      e.state.mem 212 = g.state.mem 225 ∧ (∀ i, 258 ≤ i → e.state.mem i = g.state.mem i) := by
  obtain ⟨g, hg, val, tick, pay, out⟩ := h.trace e he
  have guest := (h.guest.post g hg).1
  obtain ⟨t, exactPay, _⟩ := pop_placed ok h.saved guest.result guest.live pay.site
  have eq : t = e.state := (PMF.mem_support_pure_iff ..).mp (by
    rw [← pay.run_eq, exactPay.run_eq, PMF.mem_support_pure_iff])
  subst t
  obtain ⟨row, front, same⟩ := out.outputs ok
  have le := LinkRate.run_time_le (h.guest.segment.physical g hg)
  refine ⟨g, hg, val, tick, ?_, ?_, row, front, out.cursor, same⟩
  · rw [← h.first.clock, Nat.add_sub_of_le le, pay.clock]
  · have first := h.first.time
    have last := exactPay.time
    rw [push_length] at first
    rw [pop_length] at last
    have bound := allowance_le F rs (width rs s.mem) (g.state.time - z.time) (bits (g.state.mem 225))
    unfold allowance at bound
    omega

#print axioms call_runs
#print axioms bridge_runs
#print axioms allowance_le
#print axioms CallRun.account

end CVPRelease.TurnStack
